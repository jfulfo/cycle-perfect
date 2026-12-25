import Closed.AnyTetris
import StatementSimple

/-!
# What is claimed, on one page

**For every start-up state in the set below there are buttons to press, one set per frame and for ever, such that the
original Game Boy cartridge of Tetris is played without end in our model of the console: from some point on no game over
and no pause, and rows completed again and again.**

**The buttons depend on how the console started.** There is no single list here that works for every console.

* `rom` is the content of `rom/tetris.gb`, your own file, read while Lean compiles. Its SHA-1 is part of the claim.
* `start : Start` is a way in which the console can be when the boot program hands over to the cartridge
  (defined in `GBLean/Start.lean`, printed by `checks/Report.lean`):
  - `model`: the documented processor registers of DMG-0, of DMG-CPU A/B/C, or of the Game Boy Pocket;
  - `div`: any of the 65,536 values of the divider, the counter from which the game draws its pieces;
  - `pos`: any of the 17,556 positions of the picture within a frame;
  - `vram`, `wram`, `hram`, `oam`: any contents of the memories.
  All other hardware registers have their documented values.
  Super Game Boy, Game Boy Color and other consoles are not covered.
* `c`: the player's clock. The buttons change once per frame, every 17,556 machine cycles, and `c` says where in the frame.
  The first set of buttons is held from the hand-over, the second from 17,556 - `c` cycles later, then one per frame.
* `start.machine rom c` is the whole console at that moment. The machine is defined in `GBLean/CPU.lean` and
  `GBLean/Machine.lean` and described in `SPEC.md`.
* What the three bytes of RAM mean was found by observation; it is not proved.

Lean's kernel checked every step except six finite computations (the axioms printed below that end in `native_decide.ax_1_1`),
which ran as compiled code. So this theorem trusts the Lean compiler; two of the six ran on several cores and also trust
the part of Lean that manages this.
-/

open GB

/-- The console `m`, given these buttons, is played for ever. -/
def PlayedForever (m : Machine) (buttons : Nat → UInt8) : Prop :=
  -- the console after `n` steps: `.1` is the machine, `.2` counts the sets of buttons taken
  let console := Replay.Clocked.run gameBoy buttons (m, 0)
  -- nothing outside the model is ever touched
  (∀ n, (console n).1.bus.fault = 0) ∧
  -- from some step on, at every step: a piece is in play (FFE1 = 0, so no game over), and no pause (FFAB = 0)
  (∃ N, ∀ n, N ≤ n → (console n).1.ram 0xFFE1 = 0 ∧ (console n).1.ram 0xFFAB = 0) ∧
  -- completed rows flash (FF9C = 6) again and again
  (∀ N, ∃ n, N ≤ n ∧ (console n).1.ram 0xFF9C = 6) ∧
  -- time does not stop: every number of frames is reached
  (∀ F, ∃ n, F ≤ (console n).2)

theorem tetris_can_be_played_forever_from_every_start :
    sha1 TetrisClosed.rom = "74591cc9501af93873f9a5d3eb12da12c0723bbc" ∧
    ∀ start : Start, ∃ c, c < 17556 ∧ ∃ buttons, PlayedForever (start.machine TetrisClosed.rom c) buttons :=
  ⟨tetris_can_be_played_forever.1, AnyTetris.forever⟩

#print axioms tetris_can_be_played_forever_from_every_start
