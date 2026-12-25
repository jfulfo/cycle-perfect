/-
  Several start states, one chain.

  The states and the checks are those of `forever_of_segments`.  A further start state `T` (another
  power-on) needs only its own inputs from `T` to exactly the start of some segment `j` of the chain, in the
  prefix or in the loop; from there on it uses the segments that are already checked.
-/
import NesLean.Segments
namespace NES
open Replay

/-- what `forever_of_segments` says about the run from `T` -/
def Endless (T : Machine) : Prop :=
  ∃ u : Nat → UInt8, let c := nes.run u (T, 0)
    (∀ n, 0 < n → (c n).1.bus.fault = 0) ∧
    (∃ N, ∀ n, N ≤ n → (c n).1.bus.ram.get! 0xC0 = 4 ∧ (c n).1.bus.ram.get! 0x68 ≠ 10) ∧
    (∀ N, ∃ n, N ≤ n ∧ (c n).1.bus.ram.get! 0x56 ≠ 0) ∧
    (∀ F, ∃ n, F ≤ (c n).2)

theorem go_weaken {ok ok' : Machine → Bool} {mask : Machine → Nat} (h : ∀ m, ok m = true → ok' m = true) :
    ∀ k s acc acc' r, nes.go ok mask k s acc = some r → ∃ g, nes.go ok' (fun _ => 0) k s acc' = some (r.1, g) := by
  intro k
  induction k with
  | zero => intro s acc acc' r e; cases e
  | succ k ih =>
    intro s acc acc' r e
    unfold Clocked.go at e ⊢
    split at e
    case isFalse => cases e
    next h1 =>
    rw [ite_eq_left (h s h1)]
    dsimp only at e ⊢
    split at e
    · next h2 => rw [ite_eq_left h2]; cases e; exact ⟨_, rfl⟩
    · next h2 => rw [ite_eq_right h2]; exact ih _ _ _ _ e

theorem frames_weaken {ok ok' : Machine → Bool} {mask : Machine → Nat} (h : ∀ m, ok m = true → ok' m = true) (fuel : Nat) :
    ∀ is s acc acc' r, nes.frames ok mask fuel is s acc = some r →
      ∃ g, nes.frames ok' (fun _ => 0) fuel is s acc' = some (r.1, g) := by
  intro is
  induction is with
  | nil => intro s acc acc' r e; cases e; exact ⟨_, rfl⟩
  | cons i is ih =>
    intro s acc acc' r e
    rw [frames_cons] at e ⊢
    split at e
    case isFalse => cases e
    next h1 =>
    rw [ite_eq_left h1]
    cases hg : nes.go ok mask fuel (nes.latch s i) acc with
    | none => rw [hg] at e; cases e
    | some q =>
      rw [hg] at e
      obtain ⟨g, hg'⟩ := go_weaken h fuel _ _ acc' _ hg
      rw [hg']; exact ih _ _ _ _ e

theorem Leads.toAny {A B : Machine} {is : List UInt8} {g : Nat} (h : Leads okPlay rows A is B g) :
    ∃ g, Leads okAny (fun _ => 0) A is B g :=
  frames_weaken (fun m hm => by
    unfold okPlay at hm; simp only [Bool.and_eq_true] at hm; exact hm.1.1) frameFuel is A 0 0 _ h

/-- the last part of `forever_of_segments`: a prefix and a loop -/
theorem endless_of_leads {T S : Machine} {pre loop : List UInt8} {g h : Nat} (ne : loop ≠ [])
    (hg : Leads okAny (fun _ => 0) T pre S g) (hh : Leads okPlay rows S loop S h) (hit : h.testBit 0 = true) : Endless T := by
  obtain ⟨f1, f2, f3, f4⟩ := nes.forever okAny okPlay rows frameFuel T S pre loop ne g h hg hh
  refine ⟨_, ?_, ?_, ?_, f4⟩
  · intro n hn
    rcases Nat.lt_or_ge pre.length (nes.run (script pre loop ne) (T, 0) n).2 with q | q
    · have := f2 n q; simp only [okPlay, Bool.and_eq_true, beq_iff_eq] at this; exact this.1.1
    · have := f1 n hn q; simp only [okAny, beq_iff_eq] at this; exact this
  · obtain ⟨N, hN⟩ := f4 (pre.length + 1)
    refine ⟨N, fun n hn => ?_⟩
    have := f2 n (Nat.lt_of_lt_of_le hN (nes.count_mono _ _ _ _ hn))
    simp only [okPlay, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at this
    exact ⟨this.1.2, this.2⟩
  · intro N
    obtain ⟨n, h1, _, h3⟩ := f3 0 hit N
    refine ⟨n, h1, fun e => ?_⟩
    unfold rows at h3
    rw [e] at h3; simp at h3

/-- **Endless play from every start that reaches the chain.**  The chain (`st`, `inp`) is checked once.  The further start
`st' 0` has `m` segments of its own, the last of which ends in the start of segment `j` of the chain. -/
theorem endless_of_join (inp : Nat → List UInt8) (st : Nat → Machine) (a b : Nat) (hb : 0 < b) (hne : inp a ≠ [])
    (hpre : ∀ i, i < a → segPre (st i) (inp i) (st (i + 1)) = true)
    (hloop : ∀ i, a ≤ i → i < a + b → segLoop (st i) (inp i) (st (i + 1)) (i == a) = true)
    (hend : st (a + b) = st a)
    (inp' : Nat → List UInt8) (st' : Nat → Machine) (m j : Nat) (hj : j ≤ a + b) (hm : st' m = st j)
    (hown : ∀ i, i < m → segPre (st' i) (inp' i) (st' (i + 1)) = true) :
    Endless (st' 0) := by
  -- its own segments
  obtain ⟨g1, h1, _⟩ := chain okAny (fun _ => 0) inp' st' 0 m fun i _ hi => segPre_sound (hown i (by omega))
  rw [Nat.zero_add, hm] at h1
  -- the segments of the chain from `j` to the start of the loop
  have mid : ∃ is g, Leads okAny (fun _ => 0) (st j) is (st a) g := by
    rcases Nat.le_total j a with q | q
    · obtain ⟨g, h, _⟩ := chain okAny (fun _ => 0) inp st j (a - j) fun i _ hi => segPre_sound (hpre i (by omega))
      rw [show j + (a - j) = a by omega] at h
      exact ⟨_, g, h⟩
    · obtain ⟨g, h, _⟩ := chain okPlay rows inp st j (a + b - j) fun i l u => by
        obtain ⟨g, h1, _⟩ := segLoop_sound (hloop i (by omega) (by omega)); exact ⟨g, h1⟩
      rw [show j + (a + b - j) = a + b by omega, hend] at h
      obtain ⟨g, h⟩ := h.toAny
      exact ⟨_, g, h⟩
  obtain ⟨is, g2, h2⟩ := mid
  -- the loop
  obtain ⟨h, hh, hbits⟩ := chain okPlay rows inp st a b fun i l u => by
    obtain ⟨g, h1, _⟩ := segLoop_sound (hloop i l u); exact ⟨g, h1⟩
  rw [hend] at hh
  have hit : h.testBit 0 = true := by
    obtain ⟨g', h1, h2⟩ := segLoop_sound (hloop a (Nat.le_refl _) (by omega))
    exact hbits a g' (Nat.le_refl _) (by omega) h1 0 (h2 (by simp))
  have ne : (List.range' a b).flatMap inp ≠ [] := by
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [List.range'_succ, List.flatMap_cons]
    intro e; exact hne (List.append_eq_nil_iff.1 e).1
  exact endless_of_leads ne (Leads.append okAny (fun _ => 0) h1 h2) hh hit
end NES
