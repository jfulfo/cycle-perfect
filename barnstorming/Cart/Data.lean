import Lean
import Barn.World
import Barn.Geese
import Barn.Well
import Cart.Sha1
/-!
# The cartridge

Neither the bytes nor anything made from them is in this repository.  While this file is compiled, `barn_data%` reads
the user's own dump, `rom/barnstorming.a26`, and the contact tables, `local/tables.bin`, which `tools/tables/maketables.c`
makes from it by drawing every picture.  `rom_sha1` then has the kernel check which cartridge it is.  Which tables were
used is not part of a theorem; `check.sh` compares their SHA-1.
-/
namespace Barn
open Lean Elab Term

elab "barn_data%" n:num : term => do
  let rom ← IO.FS.readBinFile "rom/barnstorming.a26"
  unless rom.size == 4096 do throwError "expected 4096 bytes"
  if n.getNat == 0 then return mkRawNatLit (packBytes rom)
  let tab ← IO.FS.readBinFile "local/tables.bin"
  unless tab.size == 106 * 160 * 9 + 106 * 184 * 3 + 3 * 106 * 162 * 18 do throwError "table file has a wrong size"
  return mkRawNatLit (match n.getNat with | 1 => packMill tab | 2 => packBarn tab | _ => packGoose tab)

def rom : Nat := barn_data% 0
def millTable : Nat := barn_data% 1
def barnTable : Nat := barn_data% 2
def gooseTable : Nat := barn_data% 3

/-- **The world of the cartridge.** -/
def cart : World := worldOf rom millTable barnTable gooseTable

/-- This is the cartridge with SHA-1 `37266309...`. -/
theorem rom_sha1 : Sha1.sha1 rom 64 = 0x372663097b419ced64f44ef743fe8d0af4317f46 := by decide +kernel

/-! ### The facts that the bounds use -/

theorem row_mask {t row M x : Nat} (h : rowBit t row x = true) (hm : (t >>> (256 * row) % 2 ^ 256) &&& M = 0) :
    x < 256 ∧ M.testBit x = false := by
  unfold rowBit at h
  rw [Bool.and_eq_true, decide_eq_true_iff] at h
  refine ⟨h.1, ?_⟩
  have := congrArg (fun n => n.testBit x) hm
  simpa [Nat.testBit_and, h.2] using this

/-- All bits below 256 except `a` to `b`. -/
def outside (a b : Nat) : Nat := (2 ^ 256 - 1) ^^^ ((2 ^ (b + 1 - a) - 1) <<< a)

theorem mill_rows : ∀ r, r < 954 → (millTable >>> (256 * r) % 2 ^ 256) &&& outside 9 35 = 0 := by decide +kernel
theorem barn_rows : ∀ r, r < 318 → (barnTable >>> (256 * r) % 2 ^ 256) &&& outside 0 59 = 0 := by decide +kernel
theorem barn_rows2 : ∀ r, r < 318 → 240 ≤ r → (barnTable >>> (256 * r) % 2 ^ 256) &&& outside 0 58 = 0 := by decide +kernel
/-- One picture of a goose. -/
theorem goose_rows1 : ∀ k, k < 3 → ∀ y, y < 106 → ∀ q, q < 9 →
    (gooseTable >>> (256 * ((k * 106 + y) * 18 + q)) % 2 ^ 256) &&& (if 46 ≤ y then 2 ^ 256 - 1 else outside 9 35) = 0 := by
  decide +kernel
/-- Two copies. -/
theorem goose_rows2 : ∀ k, k < 3 → ∀ y, y < 106 → ∀ q, q < 9 →
    (gooseTable >>> (256 * ((k * 106 + y) * 18 + 9 + q)) % 2 ^ 256) &&&
      (if 46 ≤ y then 2 ^ 256 - 1 else outside 9 35 &&& outside 98 255) = 0 := by
  decide +kernel
theorem mill_solid : ∀ y, y < 67 → ∀ x, x < 3 → ∀ pa, pa < 3 → ∀ wa, wa < 3 →
    cart.mill (59 + y) (25 + x) pa wa = true := by decide +kernel
theorem all_bits : ∀ x, x < 256 → (2 ^ 256 - 1).testBit x = true := by decide +kernel

theorem cart_facts : Facts cart := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · intro y x pa wa h
    simp only [cart, worldOf, Bool.and_eq_true, decide_eq_true_iff] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h⟩ := h
    have := row_mask h (mill_rows _ (by omega))
    exact (show ∀ x, x < 256 → (outside 9 35).testBit x = false → 9 ≤ x ∧ x ≤ 35 by decide +kernel) x this.1 this.2
  · intro y x pa wa h1 h2 h3 h4 h5 h6
    have := mill_solid (y - 59) (by omega) (x - 25) (by omega) pa h5 wa h6
    rwa [show 59 + (y - 59) = y by omega, show 25 + (x - 25) = x by omega] at this
  · intro y x pa h
    simp only [cart, worldOf, Bool.and_eq_true, decide_eq_true_iff] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h⟩ := h
    have a := row_mask h (barn_rows _ (by omega))
    refine ⟨(show ∀ x, x < 256 → (outside 0 59).testBit x = false → x ≤ 59 by decide +kernel) x a.1 a.2, fun e => ?_⟩
    have b := row_mask h (barn_rows2 _ (by omega) (by omega))
    exact (show ∀ x, x < 256 → (outside 0 58).testBit x = false → x ≤ 58 by decide +kernel) x b.1 b.2

theorem cart_goose : GooseFacts cart := by
  refine ⟨?_, ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro k y x c a pa h
    simp only [cart, worldOf, Bool.and_eq_true, decide_eq_true_iff] at h
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h⟩ := h
    cases c
    · have e := goose_rows1 (k - 1) (by omega) (y - 20) (by omega) (a * 3 + pa) (by omega)
      rw [show ((k - 1) * 106 + (y - 20)) * 18 + (a * 3 + pa) =
        (((((k - 1) * 106 + (y - 20)) * 2 + false.toNat) * 3 + a) * 3 + pa) by simp; omega] at e
      have b := row_mask h e
      split at b
      · exact absurd b.2 (by rw [all_bits x b.1]; decide)
      · have := (show ∀ x, x < 256 → (outside 9 35).testBit x = false → 9 ≤ x ∧ x ≤ 35 by decide +kernel) x b.1 b.2
        exact ⟨by omega, .inl this⟩
    · have e := goose_rows2 (k - 1) (by omega) (y - 20) (by omega) (a * 3 + pa) (by omega)
      rw [show ((k - 1) * 106 + (y - 20)) * 18 + 9 + (a * 3 + pa) =
        (((((k - 1) * 106 + (y - 20)) * 2 + true.toNat) * 3 + a) * 3 + pa) by simp; omega] at e
      have b := row_mask h e
      split at b
      · exact absurd b.2 (by rw [all_bits x b.1]; decide)
      · have := (show ∀ x, x < 256 → (outside 9 35 &&& outside 98 255).testBit x = false → (9 ≤ x ∧ x ≤ 35) ∨ 98 ≤ x by
          decide +kernel) x b.1 b.2
        exact ⟨by omega, this.imp id fun h => ⟨h, rfl⟩⟩
  · intro t
    show (if t = 4 then byte rom (0xD06 + 4) else 0) ≤ 98
    split
    · decide +kernel
    · omega
  · intro t
    show 1 ≤ (if t = 4 then byte rom (0xD01 + 4) else 1) ∧ (if t = 4 then byte rom (0xD01 + 4) else 1) ≤ 160
    split
    · decide +kernel
    · omega

end Barn
