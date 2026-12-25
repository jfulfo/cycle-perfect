import DK.Top.Final
import DK.Tables
import DK.StartCond
/-!
# Level 22, screen 6 is never completed

`not_completed`: no named hypotheses are left.  What the theorem says and does not say: see Statement.lean and README.md.  It trusts the Lean kernel and, for the
theorems of DK/Chk (35 in all) that run through the tables, the Lean compiler (`native_decide`).
-/
namespace DK
open DK.Row
theorem movement_ok : Movement parts rom (M dataD dataH tabGround tabLadder tabFlight) := movement tables rfl rfl rfl rfl rfl rfl rfl
/-- From every start of level 22, screen 6 (`StartCond`: before or after the bonus life, timer and hit record as at the start, Jumpman, rivets and
hammers as at the start; everything else anywhere in the ranges of the start tables), with interrupts at any point of the main loop, and with any answer of
the outside world to every read of an input: as long as the game is in play mode (0C), the program never reaches the end of the level (1E85), and play
mode is only ever left for mode 0D, the death of Jumpman, never for 16h, the completed level (see `Ok` in DK/Run.lean). -/
theorem not_completed {s : S} (h : StartCond s) (n : Nat) : Ok n s :=
  not_completed_of_movement movement_ok h.1 (start_M tables startH start_ok h.2) n
end DK
#print axioms DK.not_completed
