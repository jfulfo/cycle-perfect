/-
  The closed theorem: from every start-up state in the set `Start`, the original
  Game Boy Tetris can be played for ever.

  Building it reads two tables from `tables/` and, through Closed/Tetris.lean, the user's own
  ROM and the movie, and puts their bytes into the theorem. The build products contain the
  ROM: they stay in .lake/, never commit them.

  The finite checks are evaluated by compiled code (`native_decide`). Two of them, `starts_ok` and
  `edges_ok`, run on several cores, so they also trust the task runtime of Lean.
-/
import Closed.Tetris
import GBLean.AnyDiv
namespace GB.AnyTetris

def rom : ByteArray := TetrisClosed.rom
def movie : Movie := TetrisClosed.movie
/-- hints: the resets, and which two resets serve which divider value -/
def edges : Array Edge := edgesOf (ofHex (file_hex% "tables/edges.txt"))
def cover : Array (Nat × Nat) := coverOf (ofHex (file_hex% "tables/cover.txt"))

/-- phases of the joypad clock when the LCD goes off for the first time -/
def firstPhases : List Nat := [6246, 6251, 6252, 6253, 6254, 9999, 10000, 10001]
def allPhases : List Nat := 659 :: 3452 :: 3453 :: 3454 :: 3455 :: 3456 :: 3457 :: 3458 :: 3459 :: 7200 :: 7201 :: firstPhases

/-- the movie itself (1.29 million frames), replayed in Closed/Tetris.lean -/
theorem movie_ok : checkTetris rom 0 movie = true := TetrisClosed.checked
/-- 52,668 starts x 8 phases, up to the first moment after the LCD goes off -/
theorem starts_ok : startsPar rom firstPhases = true := by native_decide
/-- ... and on to the canonical states -/
theorem mids_ok : midsPar rom firstPhases = true := by native_decide
/-- 4,094 resets -/
theorem edges_ok : edgesPar rom allPhases edges = true := by native_decide
/-- every divider value has a route -/
theorem cover_ok : coverOk firstPhases edges cover 659 (shiftOf rom movie 659) = true := by native_decide
/-- the last canonical state is the movie's own -/
theorem join_ok : sameBut (node rom 659) (joined rom movie) (shiftOf rom movie 659) = true := by native_decide

/-- **For every start-up state in `Start` there is an input sequence with which the
game never ends.**

`x` ranges over the three documented register sets (DMG-0, DMG-CPU A/B/C, Game
Boy Pocket), all 65,536 values of the divider, all 17,556 positions of the
picture, and all contents of video RAM, work RAM, high RAM and sprite memory.
`c` fixes when the player's input clock starts, `u` is one joypad byte per
17,556 M-cycles. `NeverEnds` is spelled out in GBLean/AnyStart.lean. -/
theorem forever : ∀ x : Start, ∃ c, c < 17556 ∧ ∃ u : Nat → UInt8, NeverEnds (x.machine rom c) u :=
  (mkRoutes starts_ok mids_ok edges_ok cover_ok join_ok).forever_any movie_ok

#print axioms forever

end GB.AnyTetris
