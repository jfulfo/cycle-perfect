import Cart.Code.Base
/-!
# The game's clock

It is kept in decimal digits; `n` frames of play are `n + 171 n / 256` hundredths of a second, so the fifth minute is reached
after exactly 17986 frames.
-/
namespace Barn.Code
open Barn Mach Mos Atari Sym

theorem hundredths : ∀ h, h < 100 → ∀ k, k < 2 →
    daddVal 1 (bcd h) k = bcd ((h + 1 + k) % 100) ∧ (daddCarry 1 (bcd h) k).toNat = (h + 1 + k) / 100 := by decide +kernel
theorem seconds : ∀ s, s < 60 → ∀ k, k < 2 → daddVal (bcd s) 0 k = bcd (s + k) ∧ (bcd (s + k) < 0x60 ↔ s + k < 60) := by decide +kernel

theorem clock_is : ∀ n, n ≤ timeLimit → ∃ m s h, clock n = (m, bcd s, bcd h, 171 * n % 256) ∧ s < 60 ∧ h < 100 ∧
    6000 * m + 100 * s + h = n + 171 * n / 256
  | 0, _ => ⟨0, 0, 0, rfl, by decide, by decide, rfl⟩
  | n + 1, hn => by
    unfold timeLimit at hn
    obtain ⟨m, s, h, e, h1, h2, h3⟩ := clock_is n (by unfold timeLimit; omega)
    have hk : (Nat.ble 256 (171 * n % 256 + 171)).toNat = (171 * n % 256 + 171) / 256 := by
      by_cases hh : 256 ≤ 171 * n % 256 + 171
      · rw [Nat.ble_eq_true_of_le hh]; show 1 = _; omega
      · rw [ble_0.mpr (by omega)]; omega
    have a := hundredths h h2 ((171 * n % 256 + 171) / 256) (by omega)
    have b := seconds s h1 ((h + 1 + (171 * n % 256 + 171) / 256) / 100) (by omega)
    show ∃ m' s' h', tickClock (clock n) = _ ∧ _
    rw [e]
    simp only [tickClock]
    rw [hk, a.1, a.2, b.1, show (171 * n % 256 + 171) % 256 = 171 * (n + 1) % 256 by omega]
    have hq : 171 * (n + 1) / 256 = 171 * n / 256 + (171 * n % 256 + 171) / 256 := by omega
    have hq2 : (171 * n % 256 + 171) / 256 < 2 := by omega
    generalize (171 * n % 256 + 171) / 256 = k at a b hq hq2 ⊢
    clear hk a e
    by_cases c : s + (h + 1 + k) / 100 < 60
    · rw [ite_eq_left (b.2.mpr c)]
      exact ⟨m, s + (h + 1 + k) / 100, (h + 1 + k) % 100, rfl, c, Nat.mod_lt _ (by decide), by omega⟩
    · rw [ite_eq_right (fun h => c (b.2.mp h))]
      refine ⟨m + 1, 0, (h + 1 + k) % 100, ?_, by decide, Nat.mod_lt _ (by decide), by omega⟩
      rw [show (m + 1) % 256 = m + 1 by omega]
      rfl

/-- The game looks for a 5 in the minutes. -/
theorem clock_five {n : Nat} (h : n ≤ timeLimit) : (clock n).1 = 5 ↔ n = timeLimit := by
  obtain ⟨m, s, k, e, h1, h2, h3⟩ := clock_is n h
  rw [e]; unfold timeLimit at h ⊢
  show m = 5 ↔ _
  omega

end Barn.Code
