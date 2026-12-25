import Closed.Tetris

/-!
# The simple special case, on one page

One start-up state, and one explicit list of buttons: `movies/tetris-loop.gbfm`. The main theorem, for every start-up state
of the consoles that we cover, is in `Statement.lean`.

There are buttons to press, one set per frame and for ever, such that the original Game Boy cartridge of Tetris,
switched on in our model of the console, is played without end: no game over, no pause, rows completed again and again.

* `rom` is the content of `rom/tetris.gb`, your own file, read while Lean compiles. Its SHA-1 is part of the claim.
* `play rom 0 buttons n` is the console after `n` steps from power-on. `.1` is the whole machine, `.2` counts the
  frames whose buttons have been taken. One step is an instruction, an interrupt, or an idle cycle.
* The machine is defined in `GBLean/CPU.lean` and `GBLean/Machine.lean` and described in `SPEC.md`. It starts
  with the timing that DMG-CPU revisions A, B and C have when the boot program hands over.
* What the three bytes of RAM mean was found by observation; it is not proved.

The implication "if the check succeeds, play never ends" is checked by Lean's kernel. The check itself, 1,285,904
frames of play, was evaluated by compiled code (`native_decide`), so this theorem trusts the Lean compiler. That is the
one extra axiom printed below.
-/

open GB

/-- For some endless sequence of buttons: -/
def TetrisForever (rom : ByteArray) : Prop :=
  ∃ buttons : Nat → UInt8,
    let console := play rom 0 buttons
    -- nothing outside the model is ever touched
    (∀ n, (console n).1.bus.fault = 0) ∧
    -- from some step on, at every step: a piece is in play (FFE1 = 0, so no game over), and no pause (FFAB = 0)
    (∃ N, ∀ n, N ≤ n → (console n).1.ram 0xFFE1 = 0 ∧ (console n).1.ram 0xFFAB = 0) ∧
    -- completed rows flash (FF9C = 6) again and again
    (∀ N, ∃ n, N ≤ n ∧ (console n).1.ram 0xFF9C = 6) ∧
    -- time does not stop: every number of frames is reached
    (∀ F, ∃ n, F ≤ (console n).2)

theorem tetris_can_be_played_forever :
    sha1 TetrisClosed.rom = "74591cc9501af93873f9a5d3eb12da12c0723bbc" ∧ TetrisForever TetrisClosed.rom := by
  have h := TetrisClosed.checked
  simp only [checkTetris, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1, TetrisClosed.forever⟩

#print axioms tetris_can_be_played_forever
