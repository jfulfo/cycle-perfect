import Cartridge.Rom
import Dragster.Machine.Fast
import Dragster.Replays

/-!
# Races played on the cartridge inside the kernel

`rom_run name : moves, a, b` plays `moves` (player 0's inputs, one per step) on the cartridge from power-on:
a few frames of waiting, Reset, then the race.  It adds the theorem `name`: from the state at the start of
frame `a` the state at the start of frame `b` (or at the finish branch) can be reached.  The states are
computed by compiled code, which nobody has to trust: the kernel runs every frame again.
-/

namespace Dragster.Runs
open Lean Elab Mos Atari Fast Cartridge

/-- What the chips answer during a frame: player 0's stick and button, the Reset switch; the timer is always
at 0 and nothing else is pressed. -/
def pad (reset fire left : Bool) : Io := fun a =>
  bif Nat.beq a 0x280 then (bif left then 0xBF else 0xFF)
  else bif Nat.beq a 0x282 then (bif reset then 0xFE else 0xFF)
  else bif Nat.beq a 0x0C then (bif fire then 0x3F else 0xBF)
  else bif Nat.beq a 0x0D then 0xBF
  else 0

/-- The state at power-on that is used here: everything 0. -/
def start : Cpu := ⟨0, 0, 0, 0, 0xF000, false, false, false, false, false, false⟩

/-- To the next visit of `$F016`, or to the finish branch about to be taken. -/
partial def frame (io : Io) (c : Cpu) (r n : Nat) : Cpu × Nat × Nat :=
  match step c (⟨ntsc, r, io⟩ : PMem) with
  | none => (c, r, 0)
  | some (c, m) =>
    if c.pc = 0xF016 || (c.pc = 0xF39E && !c.z) || n > 20000 then (c, m.ram, n + 1) else frame io c m.ram (n + 1)

structure Frame where
  reset : Bool
  input : Input
  steps : Nat
  c : Cpu
  r : Nat

instance : Inhabited Frame := ⟨false, idle, 0, start, 0⟩

/-- All frames of a race, with the state after each. -/
def race (moves : List (Nat × Input)) : Array Frame := Id.run do
  let inputs := (moves.flatMap fun (n, i) => List.replicate n i).toArray
  let mut c := start
  let mut r := 0
  let mut j := 0
  let mut pressed := false
  let mut out := #[]
  for k in [0:700] do
    let f := cellOf r 1
    let press := !pressed && k > 1 && f % 16 = 15
    let i := if pressed && f % 2 = 0 then inputs.getD j idle else idle
    let (c', r', n) := frame (pad press i.fire i.left) c r 0
    if pressed && f % 2 = 0 then j := j + 1
    if press then pressed := true
    c := c'; r := r'
    out := out.push ⟨press, i, n, c, r⟩
    if c.pc = 0xF39E then break
  return out

instance : ToExpr Cpu where
  toTypeExpr := mkConst ``Cpu
  toExpr c := mkAppN (mkConst ``Cpu.mk) #[mkRawNatLit c.a, mkRawNatLit c.x, mkRawNatLit c.y, mkRawNatLit c.sp,
    mkRawNatLit c.pc, toExpr c.c, toExpr c.z, toExpr c.i, toExpr c.d, toExpr c.v, toExpr c.n]

unsafe def evalMoves (t : Syntax) : Term.TermElabM (List (Nat × Input)) := do
  Term.evalTerm (List (Nat × Input)) (← Term.elabTerm (← `(List (Nat × Input))) none) t

syntax (name := romRun) "rom_run " ident " : " term ", " num ", " num : command

@[command_elab romRun]
unsafe def elabRomRun : Command.CommandElab := fun stx => do
  let name := (← getCurrNamespace) ++ stx[1].getId
  let a := stx[5].isNatLit?.getD 0
  let b := stx[7].isNatLit?.getD 0
  let fs := race (← Command.liftTermElabM (evalMoves stx[3]))
  let st (k : Nat) : Expr × Expr := if k = 0 then (toExpr start, mkRawNatLit 0) else
    let f := fs[k - 1]!; (toExpr f.c, mkRawNatLit f.r)
  let rom := mkConst ``ntsc
  let runs (i j : Nat) := mkAppN (mkConst ``Fast.Runs) #[rom, (st i).1, (st i).2, (st j).1, (st j).2]
  let b := min b fs.size
  let mut whole := mkAppN (mkConst ``Fast.Runs.refl) #[rom, (st a).1, (st a).2]
  for k in [a:b] do
    let f := fs[k]!
    let io := mkAppN (mkConst ``pad) #[toExpr f.reset, toExpr f.input.fire, toExpr f.input.left]
    let n := mkRawNatLit f.steps
    let val := mkAppN (mkConst ``Fast.chunk_sound) #[rom, io, n, (st k).1, (st (k + 1)).1, (st k).2,
      (st (k + 1)).2, mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)]
    let nm := name ++ Name.mkSimple s!"frame{k}"
    Command.liftCoreM <| addDecl <| .thmDecl { name := nm, levelParams := [], type := runs k (k + 1), value := val }
    whole := mkAppN (mkConst ``Fast.Runs.trans) #[rom, (st a).1, (st k).1, (st (k + 1)).1, (st a).2, (st k).2,
      (st (k + 1)).2, whole, mkConst nm]
  Command.liftCoreM <| addDecl <| .thmDecl { name, levelParams := [], type := runs a b, value := whole }
  logInfo m!"{name}: frames {a} to {b} of {fs.size}, {(fs.toList.drop a |>.take (b - a)).foldl (· + ·.steps) 0} instructions; the race ends at pc {(fs.back!).c.pc}"

/-- `falseStart` eight steps later and with one input left out.  Player 0 crosses the line at 3.3734 s, marked
EARLY, while the other player's clock shows 3.3400. -/
def lateFalseStart : List (Nat × Input) :=
  let l := List.replicate 8 idle ++ falseStart.flatMap fun (n, i) => List.replicate n i
  (l.set 112 idle).map fun i => (1, i)

end Dragster.Runs
