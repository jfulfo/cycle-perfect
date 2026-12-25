import Lean
import DK.Graph
/-! `cert% "name"` reads a certificate (table of ranges, driving data, symbolic states) written by GenMain into the git-ignored folder
`private/cert` and inserts it as data.  Nothing in it is trusted: the theorems check it in the kernel.  It is not committed because it is
derived from the game's screen data.  Same idea as `eval_states%` in the Dragster proof in this repository. -/
namespace DK
open Lean Elab Term

deriving instance ToExpr for O1
deriving instance ToExpr for O2
deriving instance ToExpr for O3
deriving instance ToExpr for E
deriving instance ToExpr for V
deriving instance ToExpr for R
instance : ToExpr (File V) where
  toExpr f := mkAppN (Lean.mkConst ``File.mk) (#[Lean.mkConst ``V] ++ #[f.a, f.b, f.c, f.d, f.e, f.h, f.l, f.xh, f.xl, f.yh, f.yl, f.sf, f.zf, f.hf, f.pf, f.nf, f.cy, f.xf, f.t, f.u].map toExpr)
  toTypeExpr := mkApp (Lean.mkConst ``File) (Lean.mkConst ``V)
deriving instance ToExpr for AS

instance : Inhabited R := ⟨.a⟩
abbrev P := StateT (List Nat) Option
def P.nat : P Nat := do match ← get with | a :: l => set l; pure a | [] => failure
partial def P.many {α} (p : P α) : P (List α) := do let n ← P.nat; (List.range n).mapM fun _ => p
def P.v : P V := do
  let lo ← P.nat; let hi ← P.nat; let z ← P.nat
  match ← P.nat with
  | 0 => pure ⟨lo, hi, z, none⟩
  | 1 => pure ⟨lo, hi, z, some (.k (← P.nat))⟩
  | 3 => pure ⟨lo, hi, z, some pswE⟩
  | _ => pure ⟨lo, hi, z, some (.v (← P.nat))⟩
def P.file : P (File V) := do
  match ← (List.range 20).mapM fun _ => P.v with
  | [a, b, c, d, e, h, l, xh, xl, yh, yl, sf, zf, hf, pf, nf, cy, xf, t, u] => pure ⟨a, b, c, d, e, h, l, xh, xl, yh, yl, sf, zf, hf, pf, nf, cy, xf, t, u⟩
  | _ => failure
def P.state : P AS := do
  let pc ← P.nat; let f ← P.file; let stk ← P.many P.v; let sto ← P.many (do let a ← P.nat; let v ← P.v; pure (a, v))
  pure ⟨f, stk, sto, pc⟩
def regOf (n : Nat) : R := ([.a, .b, .c, .d, .e, .h, .l] : List R).getD n .a
/-- balanced search tree of a sorted list -/
partial def mkCT {α} [Inhabited α] (l : Array (Nat × α)) (i j : Nat) : CT α :=
  if i ≥ j then .nil else let m := (i + j) / 2; let p := l.getD m default; .node (mkCT l i m) p.1 p.2 (mkCT l (m + 1) j)
def P.cert : P (Nat × Nat × Nat × List Nat × CT (R × List Nat) × CT (List AS)) := do
  let T ← P.nat; let stop ← P.nat; let masked ← P.nat; let ex ← P.many P.nat
  let cs ← P.many (do let pc ← P.nat; let q ← P.nat; let l ← P.many P.nat; pure (pc, (regOf q, l)))
  let ns ← P.many (do let p ← P.nat; let l ← P.many P.state; pure (p, l))
  pure (T, stop, masked, ex, mkCT cs.toArray 0 cs.length, mkCT ns.toArray 0 ns.length)

partial def ctExpr {α} [ToExpr α] : CT α → Expr
  | .nil => mkApp (Lean.mkConst ``CT.nil) ty
  | .node l k v r => mkAppN (Lean.mkConst ``CT.node) #[ty, ctExpr l, mkRawNatLit k, toExpr v, ctExpr r]
where ty := toTypeExpr α

elab "cert% " f:str : term => do
  let path := s!"{(← IO.getEnv "DKCERT").getD "../private/cert"}/{f.getString}.txt"
  let toks := (← IO.FS.readFile path).splitToList (·.isWhitespace) |>.filterMap String.toNat?
  let some ((T, stop, masked, ex, cs, ns), _) := P.cert.run toks | throwError "bad certificate {path}"
  let d := mkAppN (Lean.mkConst ``Drive.mk) #[mkRawNatLit stop, ctExpr cs, toExpr (masked == 1)]
  return ShareCommon.shareCommon' (mkAppN (Lean.mkConst ``Cert.mk) #[mkRawNatLit T, d, toExpr ex, ctExpr ns])

/-- closes `a = b` with `Eq.refl a` and leaves the comparison of the two sides to the kernel (the elaborator is not good at large numbers) -/
elab "kernel_rfl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some (_, a, _) := (← instantiateMVars (← g.getType)).eq? | throwError "not an equation"
  g.assign (← g.withContext (Lean.Meta.mkEqRefl a))
  Lean.Elab.Tactic.replaceMainGoal []
end DK
