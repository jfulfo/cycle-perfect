/-
  The closed theorem about Tetris.  Building it reads the user's own ROM and a
  movie from `movies/` (the ROM is git-ignored) and puts their bytes into the theorem:

    cp YOUR_DUMP rom/tetris.gb
    lake build Closed.Tetris

  The finite check is evaluated by compiled code (`native_decide`), in one piece and without
  tasks. Importing GBLean.Par makes the compiler use the faster replay of GBLean/Fast.lean, which
  is proved equal to the original one; nothing else changes. Closed/TetrisPieces.lean is faster still.
  The build products contain the ROM: they stay in .lake/, never commit them.
-/
import GBLean.Embed
import GBLean.Par
namespace GB.TetrisClosed

def rom : ByteArray := ofHex (file_hex% "rom/tetris.gb")
def movie : Movie := movieOf rom (ofHex (file_hex% "movies/tetris-loop.gbfm"))

theorem checked : checkTetris rom 0 movie = true := by native_decide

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

end GB.TetrisClosed
