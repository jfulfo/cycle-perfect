import Dragster.Soundness

/-!
# From whole races to the timed part

Before the clock starts, a run that is not EARLY is still in neutral and standing still
(`startCars_next`).  So every legal run enters the timed part in one of the 64 `startCars` at distance
0, and a bound for those bounds every legal run (`clock_gt_of_noFinish`).
-/

namespace Dragster

/-- Half the frame counter modulo 8 at step `k`: all of the frame counter that matters. -/
def Start.phaseAt (s : Start) (k : Nat) : Nat := (s.frameAt k / 2) % 8

/-- The first step in which the clock ticks. -/
def Start.clockStart (s : Start) : Nat := (s.countdown + 1) / 2

theorem and_rpmMask (x g : Nat) : x &&& rpmMask g = (2 * ((x / 2) % 8)) &&& rpmMask g := by
  have key : ∀ y m, m = 0 ∨ m = 2 ∨ m = 6 ∨ m = 14 → y &&& m = (y % 16) &&& m := by
    intro y m hm
    have h15 : m = 15 &&& m := by rcases hm with h | h | h | h <;> subst h <;> decide
    rw [h15, ← Nat.and_assoc, ← Nat.and_assoc, show (15 : Nat) = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  have small : ∀ y, y < 16 → ∀ m, m = 0 ∨ m = 2 ∨ m = 6 ∨ m = 14 → y &&& m = (2 * (y / 2)) &&& m := by
    intro y hy m hm
    rcases hm with h | h | h | h <;> subst h <;> revert y <;> decide
  have hm : rpmMask g = 0 ∨ rpmMask g = 2 ∨ rpmMask g = 6 ∨ rpmMask g = 14 := by
    unfold rpmMask; split <;> simp
  rw [key x _ hm, small (x % 16) (by omega) _ hm]
  congr 1; omega

theorem Car.next_frame (c : Car) (frame : Nat) (i : Input) :
    c.next frame i = c.next (2 * ((frame / 2) % 8)) i := by
  unfold Car.next throttle
  simp only [← and_rpmMask]

/-- Before the clock starts, a legal step keeps the car among the `startCars`. -/
theorem startCars_next : ∀ ph, ph < 8 → ∀ c, c ∈ startCars → ∀ fire left,
    ∀ c', c' ∈ c.next (2 * ph) ⟨fire, left⟩ → (c.held && !left) = true ∨ c' ∈ startCars := by
  decide +kernel

theorem startCars_speed : ∀ c, c ∈ startCars → c.speed = 0 := by decide

/-- What we know about a run after `k` steps, if nobody can finish within `N` timed steps. -/
def Inv (s : Start) (N k : Nat) (r : Race) : Prop :=
  r.early = true ∨
  match r.status with
  | .blown => True
  | .timedOut => True
  | .finished => N < r.clock
  | .racing =>
    (k ≤ s.clockStart ∧ r.clock = 0 ∧ r.dist = 0 ∧ r.car ∈ startCars) ∨
    (s.clockStart ≤ k ∧ ¬ CanFinish (s.phaseAt k) (N - r.clock) r.car r.dist)

theorem finish_iff (d : Nat) : finishPosition < d / 256 ↔ finishDist ≤ d := by
  unfold finishPosition finishDist; omega

theorem phaseAt_succ (s : Start) (k : Nat) : s.phaseAt (k + 1) = (s.phaseAt k + 1) % 8 := by
  unfold Start.phaseAt Start.frameAt; omega

theorem Race.step_early {frame cd : Nat} {i : Input} {r : Race} (h : r.early = true) :
    (r.step frame cd i).early = true := by
  unfold Race.step
  split
  · exact h
  · simp only
    repeat' split
    all_goals simp [h]

/-- One timed step preserves the invariant. -/
theorem inv_timed {s : Start} {N k : Nat} {r : Race} {i : Input} (hk : s.clockStart ≤ k)
    (hr : r.status = .racing) (hf : ¬ CanFinish (s.phaseAt k) (N - r.clock) r.car r.dist) :
    Inv s N (k + 1) (r.step (s.frameAt k) (s.countdownAt k) i) := by
  have hcd : s.countdownAt k = 0 := by
    unfold Start.countdownAt; unfold Start.clockStart at hk; omega
  have hm : N ≤ r.clock ∨ ∃ m, N - r.clock = m + 1 ∧ N - (r.clock + 1) = m := by
    rcases Nat.lt_or_ge r.clock N with h | h
    · exact .inr ⟨N - r.clock - 1, by omega, by omega⟩
    · exact .inl h
  unfold Race.step
  rw [ite_eq_right (by simp [hr])]
  simp only [hcd, ite_true]
  split
  · exact .inr trivial
  split
  · rename_i hfin
    refine .inr ?_
    show N < r.clock + 1
    rcases hm with h | ⟨m, h1, _⟩
    · omega
    · rw [h1] at hf
      exact absurd (.inl ((finish_iff _).mp hfin.2)) hf
  · split
    · exact .inr trivial
    · rename_i c' hn
      refine .inr (.inr ⟨by omega, ?_⟩)
      show ¬ CanFinish _ (N - (r.clock + 1)) c' (r.dist + r.car.speed)
      rcases hm with h | ⟨m, h1, h2⟩
      · rw [show N - (r.clock + 1) = 0 by omega]; exact id
      · rw [h1] at hf
        rw [h2, phaseAt_succ]
        intro hc
        refine hf (.inr ⟨i, c', ?_, hc⟩)
        rw [← hn, Car.next_frame _ (s.frameAt k)]; rfl

theorem initial_mem : ∀ rpm : Fin 32, (Race.initial rpm).car ∈ startCars := by decide

theorem inv_run {s : Start} {N : Nat} (hN : NoFinishWithin (s.phaseAt s.clockStart) N)
    (inputs : Nat → Input) : ∀ k, Inv s N k (run s inputs k) := by
  intro k
  induction k with
  | zero => exact .inr (.inl ⟨Nat.zero_le _, rfl, rfl, initial_mem s.rpm⟩)
  | succ k ih =>
    rw [run]
    generalize run s inputs k = r at ih
    generalize inputs k = i
    rcases ih with h | h
    · exact .inl (Race.step_early h)
    cases hr : r.status with
    | blown => rw [hr] at h; unfold Race.step; exact .inr (by simp [hr])
    | timedOut => rw [hr] at h; unfold Race.step; exact .inr (by simp [hr])
    | finished => rw [hr] at h; unfold Race.step; exact .inr (by simpa [hr] using h)
    | racing =>
      rw [hr] at h
      rcases h with ⟨hk, hc, hd, hcar⟩ | ⟨hk, hf⟩
      · by_cases hK : k = s.clockStart
        · subst hK
          refine inv_timed (Nat.le_refl _) hr ?_
          rw [hc, hd]; exact hN _ hcar
        · have hcd : s.countdownAt k ≠ 0 := by
            unfold Start.countdownAt; unfold Start.clockStart at hK hk; omega
          have hv := startCars_speed _ hcar
          have hnx := startCars_next (s.phaseAt k) (Nat.mod_lt _ (by omega)) _ hcar i.fire i.left
          have hfr := Car.next_frame r.car (s.frameAt k) i
          unfold Start.phaseAt at hnx
          rw [← hfr] at hnx
          unfold Race.step
          rw [ite_eq_right (by simp [hr])]
          simp only [hv, hcd, hc, ite_false, ne_eq, not_true_eq_false, false_and,
            show ¬ clockLimit ≤ 0 * tick by decide]
          cases hn : r.car.next (s.frameAt k) i with
          | none => exact .inr trivial
          | some c' =>
            rcases hnx c' hn with h | h
            · exact .inl (by simp [h])
            · exact .inr (.inl ⟨by omega, rfl, by simp [hd], h⟩)
      · exact inv_timed hk hr hf

/-- If the start cars cannot finish within `N` timed steps, every legal finish takes more than `N`. -/
theorem clock_gt_of_noFinish {s : Start} {N : Nat} (hN : NoFinishWithin (s.phaseAt s.clockStart) N)
    {inputs : Nat → Input} {n : Nat} (h : LegalFinish s inputs n) : N < (run s inputs n).clock := by
  have hi := inv_run hN inputs n
  rcases hi with he | hi
  · rw [(h.2 n (Nat.le_refl _)).1] at he; cases he
  · rw [h.1] at hi; exact hi

/-- Only `frame / 2 % 8` matters. -/
theorem run_congr_frame {f f' : Nat} (h : f / 2 % 8 = f' / 2 % 8) (cd : Nat) (rpm : Fin 32)
    (inputs : Nat → Input) (n : Nat) : run ⟨f, cd, rpm⟩ inputs n = run ⟨f', cd, rpm⟩ inputs n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run, run, ih]
    unfold Race.step
    rw [Car.next_frame _ (Start.frameAt ⟨f, cd, rpm⟩ n), Car.next_frame _ (Start.frameAt ⟨f', cd, rpm⟩ n)]
    have : Start.frameAt ⟨f, cd, rpm⟩ n / 2 % 8 = Start.frameAt ⟨f', cd, rpm⟩ n / 2 % 8 := by
      unfold Start.frameAt; simp only; omega
    rw [this]
    rfl

/-! ### EARLY and BLOWN are never forgotten -/

theorem early_mono (s : Start) (inputs : Nat → Input) {k n : Nat} (hkn : k ≤ n)
    (h : (run s inputs k).early = true) : (run s inputs n).early = true := by
  induction hkn with
  | refl => exact h
  | step _ ih => exact Race.step_early ih

theorem blown_mono (s : Start) (inputs : Nat → Input) {k n : Nat} (hkn : k ≤ n)
    (h : (run s inputs k).status = .blown) : (run s inputs n).status = .blown := by
  induction hkn with
  | refl => exact h
  | step _ ih => rw [run]; unfold Race.step; simp [ih]

/-- To see that a finish is legal it is enough to look at the end of the run. -/
theorem legalFinish_iff (s : Start) (inputs : Nat → Input) (n : Nat) :
    LegalFinish s inputs n ↔
      (run s inputs n).status = .finished ∧ (run s inputs n).early = false := by
  constructor
  · intro h; exact ⟨h.1, (h.2 n (Nat.le_refl _)).1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun k hk => ⟨?_, ?_⟩⟩
    · cases h : (run s inputs k).early with
      | false => rfl
      | true => rw [early_mono s inputs hk h] at h2; cases h2
    · intro h; rw [blown_mono s inputs hk h] at h1; cases h1

/-- The clock of a race that has not timed out is below its limit, so the display never wraps. -/
theorem clock_lt (s : Start) (inputs : Nat → Input) (n : Nat)
    (h : (run s inputs n).status ≠ .timedOut) : (run s inputs n).clock * tick < clockLimit := by
  induction n with
  | zero => simp [run, Race.initial, clockLimit]
  | succ n ih =>
    rw [run] at h ⊢
    generalize run s inputs n = r at ih h
    generalize s.countdownAt n = cd at h
    unfold Race.step at h ⊢
    by_cases hr : r.status = .racing
    · have ih := ih (by simp [hr])
      simp only [hr, ne_eq, not_true_eq_false, ite_false] at h ⊢
      generalize (if cd = 0 then r.clock + 1 else r.clock) = c at h ⊢
      by_cases hc : clockLimit ≤ c * tick
      · simp [hc] at h
      · rw [ite_eq_right hc]
        repeat' split
        all_goals exact Nat.lt_of_not_le hc
    · simp only [ne_eq, hr, not_false_eq_true, ite_true] at h ⊢
      exact ih h

end Dragster
