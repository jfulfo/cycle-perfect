import Lean
import Mach.Run

/-! `eval_states% t` runs `t` with the compiled evaluator while the file is compiled and inserts the
result as data.  Nothing is trusted: the theorems check that data again, in the kernel.
Adapted from the Dragster project next door (`Dragster/Machine/Eval.lean`). -/

namespace Mach.Sym
open Lean Elab Term Meta

deriving instance ToExpr for U
deriving instance ToExpr for B
deriving instance ToExpr for T
deriving instance ToExpr for E
deriving instance ToExpr for SState

unsafe def evalStatesImpl (e : Expr) : TermElabM (List SState) :=
  evalExpr (List SState) (mkApp (mkConst ``List [0]) (mkConst ``SState)) e

@[implemented_by evalStatesImpl] opaque evalStates (e : Expr) : TermElabM (List SState)

elab "eval_states% " t:term : term => do
  let ty := mkApp (mkConst ``List [0]) (mkConst ``SState)
  let e ← elabTermEnsuringType t ty
  synthesizeSyntheticMVarsNoPostponing
  let v ← evalStates (← instantiateMVars e)
  return toExpr v

/-! ### Finding templates (untrusted) -/

def keepLit : V → V
  | some (.lit n) => some (.lit n)
  | _ => none

/-- Forget everything about a state except literal index registers and a few literal cells. -/
def generalize (forgetX forgetY : Nat → Bool) (cells : List Nat) (facts : Facts) (o : SState) : SState :=
  { a := none, x := bif forgetX o.pc then none else keepLit o.x, y := bif forgetY o.pc then none else keepLit o.y
    sp := keepLit o.sp, pc := o.pc, c := none, z := none
    d := keepLit o.d, n := none, v := none
    cells := cells.filterMap fun i => match getCell o.cells i with
      | some (.lit n) => some (i, some (.lit n))
      | _ => none
    facts := facts.filter fun f => o.facts.any fun g => Nat.beq g.2 f.2 && g.1.same f.1 }

/-- Starting from `work`, find templates at the `stop` addresses that lead to each other. -/
partial def explore (rom mark : Nat) (stop exit forgetX forgetY : Nat → Bool) (cells : List Nat) (facts : Facts)
    (work found : List SState) : List SState :=
  match work with
  | [] => found
  | σ :: work =>
    if found.contains σ then explore rom mark stop exit forgetX forgetY cells facts work found
    else if exit σ.pc then explore rom mark stop exit forgetX forgetY cells facts work (σ :: found)
    else match run rom mark stop 5000 σ with
      | none => explore rom mark stop exit forgetX forgetY cells facts work ({ σ with facts := [(.lit 999, 0)] } :: found)
      | some outs => explore rom mark stop exit forgetX forgetY cells facts
          (outs.map (generalize forgetX forgetY cells facts) ++ work) (σ :: found)

end Mach.Sym
