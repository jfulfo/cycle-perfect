import DK.StartCond
/-!
# The start condition is not empty

An example, not used by the main theorem (checked with `native_decide`: the kernel runs out of memory on it).  A state built from the tables satisfies `StartCond`, once before and once after the bonus life.  It is an artificial state (every cell that
may vary has the lowest value of its range).  That real starts satisfy the condition is tested by StartMain.lean, because records of the RAM are not committed.
-/
namespace DK
open DK.Row
def exRam (T : Nat) : Ram := fun a =>
  match ((startCells ++ [(0x62B1, 4), (0x62B4, 212), (0x6386, 0), (0x6387, 0), (0x62B3, 212), (0x6350, 0), (0x6345, 0)] : List (Nat × Nat))).find? fun p => Nat.beq p.1 a with
  | some p => p.2
  | none => let g := gl T a; bif Nat.beq (cls T a) 4 then 255 else bif choiceC (cls T a) then g % 256 else bif Nat.ble 4 (cls T a) then (g % 256 + 1) / 2 * 2 else g % 256
def exState (T : Nat) : S := { f := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, sp := 0x6C00, pc := 0x2BD, m := { rom := rom, ram := exRam T, io := fun _ => 0, x := 0 } }
theorem start_before : StartCond (exState Seg.MA.T) := by native_decide
theorem start_after : StartCond (exState Seg.MC.T) := by native_decide
end DK
