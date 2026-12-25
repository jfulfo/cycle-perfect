import DK.MoveProof
import DK.Chk.G
import DK.Chk.F0
import DK.Chk.F1
import DK.Chk.F2
import DK.Chk.F3
import DK.Chk.F4
import DK.Chk.F5
import DK.Chk.F6
import DK.Chk.F7
import DK.Chk.F8
import DK.Chk.F9
import DK.Chk.F10
import DK.Chk.F11
import DK.Chk.F12
import DK.Chk.F13
import DK.Chk.F14
import DK.Chk.F15
import DK.Chk.F16
import DK.Chk.F17
import DK.Chk.F18
import DK.Chk.F19
import DK.Chk.F20
import DK.Chk.F21
import DK.Chk.F22
import DK.Chk.F23
import DK.Chk.F24
import DK.Chk.F25
import DK.Chk.F26
import DK.Chk.F27
import DK.Chk.F28
import DK.Chk.F29
import DK.Chk.F30
import DK.Chk.F31
/-!
# The tables are checked

HERE (in the files DK/Chk/*.lean), AND ONLY HERE, `native_decide` IS USED: `ground_ok`, `ladder_ok`, `start_ok` and `flight_ok0` .. `flight_ok31` run the
calculation of a frame on every row (some million frames, many of them repeated).  The kernel can do the same calculation, but would need days.  These
theorems, and everything that uses them, therefore trust the Lean compiler in addition to the kernel.  The distances are checked by the kernel.
-/
namespace DK.Row
theorem dist_ok : Dist dataD dataH := ⟨by decide +kernel, by decide +kernel⟩
theorem startH : fld dataH (9 * 255 + 8) = 0 := by decide +kernel
theorem all_parts {p : Nat → Nat → Bool} : ∀ t : Tab, (∀ i, i < 32 → t.all (onlyPart p i) = true) → t.all p = true
  | .nil, _ => rfl
  | .node l c w r, h => by
    have g : ∀ i, i < 32 → onlyPart p i c w = true ∧ l.all (onlyPart p i) = true ∧ r.all (onlyPart p i) = true := fun i hi => by
      have := h i hi
      simpa only [Tab.all, Bool.and_eq_true] using this
    have h1 := (g (partOf c) (Nat.mod_lt _ (by decide))).1
    unfold onlyPart at h1
    rw [Nat.beq_refl] at h1
    simp only [Tab.all, Bool.and_eq_true]
    exact ⟨h1, all_parts l fun i hi => (g i hi).2.1, all_parts r fun i hi => (g i hi).2.2⟩
theorem flight_ok : tabFlight.all (rowF dataD tabGround tabLadder tabFlight) = true := by
  refine all_parts _ fun i hi => ?_
  show checkFlight i = true
  match i, hi with
  | 0, _ => exact flight_ok0
  | 1, _ => exact flight_ok1
  | 2, _ => exact flight_ok2
  | 3, _ => exact flight_ok3
  | 4, _ => exact flight_ok4
  | 5, _ => exact flight_ok5
  | 6, _ => exact flight_ok6
  | 7, _ => exact flight_ok7
  | 8, _ => exact flight_ok8
  | 9, _ => exact flight_ok9
  | 10, _ => exact flight_ok10
  | 11, _ => exact flight_ok11
  | 12, _ => exact flight_ok12
  | 13, _ => exact flight_ok13
  | 14, _ => exact flight_ok14
  | 15, _ => exact flight_ok15
  | 16, _ => exact flight_ok16
  | 17, _ => exact flight_ok17
  | 18, _ => exact flight_ok18
  | 19, _ => exact flight_ok19
  | 20, _ => exact flight_ok20
  | 21, _ => exact flight_ok21
  | 22, _ => exact flight_ok22
  | 23, _ => exact flight_ok23
  | 24, _ => exact flight_ok24
  | 25, _ => exact flight_ok25
  | 26, _ => exact flight_ok26
  | 27, _ => exact flight_ok27
  | 28, _ => exact flight_ok28
  | 29, _ => exact flight_ok29
  | 30, _ => exact flight_ok30
  | 31, _ => exact flight_ok31
  | n + 32, h => omega
theorem tables : Tables dataD dataH tabGround tabLadder tabFlight := ⟨dist_ok, ground_ok, ladder_ok, flight_ok⟩
end DK.Row
