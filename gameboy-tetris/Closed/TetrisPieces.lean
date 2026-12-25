/-
  The same theorem as in Closed/Tetris.lean, with the replay cut into pieces that are checked at the
  same time.  Building it reads the user's own ROM and a
  movie from `movies/` (the ROM is git-ignored) and puts their bytes into the theorem:

    sh check.sh pieces

  The pieces are joined by machine states ("snapshots") in local/tetris.snap, which `snap` makes from your
  ROM. They are only hints: a wrong one makes the check fail (GBLean/Par.lean). Compared with
  Closed/Tetris.lean this also trusts the task runtime of Lean, the part that runs work on several cores.
  The build products contain the ROM: they stay in .lake/, never commit them.
-/
import GBLean.Embed
import GBLean.Par
namespace GB.TetrisPieces

def rom : ByteArray := ofHex (file_hex% "rom/tetris.gb")
def movie : Movie := movieOf rom (ofHex (file_hex% "movies/tetris-loop.gbfm"))

def snaps : List (Nat × Machine) := snapsOf rom (ofHex (file_hex% "local/tetris.snap"))

theorem checked : checkTetris rom 0 movie = true := checkTetrisPar_sound (snaps := snaps) (by native_decide)

/-- Game Boy Tetris can be played for ever. -/
theorem forever :
    ∃ u : Nat → UInt8,
      let c := play rom 0 u
      (∀ n, (c n).1.bus.fault = 0) ∧
      (∃ N, ∀ n, N ≤ n → (c n).1.ram stateByte = 0 ∧ (c n).1.ram pauseByte = 0) ∧
      (∀ N, ∃ n, N ≤ n ∧ (c n).1.ram flashByte = 6) ∧
      (∀ F, ∃ n, F ≤ (c n).2) :=
  tetris_forever _ _ _ checked

#print axioms forever

end GB.TetrisPieces
