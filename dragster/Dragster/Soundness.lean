import Dragster.Checker

/-!
# Why the finite check is enough

* `CanFinish ph m c d`: from car `c` at distance `d`, some choice of inputs crosses the line within
  `m` timed steps.
* `CanFinish.more_distance`: **dominance**.  More distance with the same car is never worse.
* `CanFinish.within_reach`: **pruning**.  Nobody covers more than `reach speed m` in `m` steps.
* `LayerBound.step`: an accepted layer of a certificate rules out finishing from every car it covers.
-/

namespace Dragster

/-- Some choice of inputs crosses the finish line within `m` timed steps, starting with car `c` at
distance `d`, when half the frame counter is `ph` modulo 8. -/
def CanFinish : Nat → Nat → Car → Nat → Prop
  | _, 0, _, _ => False
  | ph, m + 1, c, d =>
    finishDist ≤ d + c.speed ∨
      ∃ i c', c.next (2 * ph) i = some c' ∧ CanFinish ((ph + 1) % 8) m c' (d + c.speed)

/-- **Dominance.**  With the same car, more distance is never worse. -/
theorem CanFinish.more_distance {m : Nat} : ∀ {ph : Nat} {c : Car} {d d' : Nat},
    d ≤ d' → CanFinish ph m c d → CanFinish ph m c d' := by
  induction m with
  | zero => intro _ _ _ _ _ h; exact h
  | succ m ih =>
    intro ph c d d' hd h
    rcases h with h | ⟨i, c', hn, h⟩
    · exact .inl (by omega)
    · exact .inr ⟨i, c', hn, ih (by omega) h⟩

/-- Facts that hold for every car the rules can produce. -/
structure Car.Ok (c : Car) : Prop where
  gear : c.gear ≤ 4
  speed : c.speed ≤ 255

theorem speedLimit_le : ∀ rpm, rpm < 32 → ∀ g, g < 5 → speedLimit rpm g ≤ 252 := by decide

/-- One step: the car stays `Ok`, and speed rises by at most 2 and never above 255. -/
theorem Car.next_bounds {frame : Nat} {i : Input} {c c' : Car} (hc : c.Ok)
    (h : c.next frame i = some c') : c'.Ok ∧ c'.speed ≤ min (c.speed + 2) 255 := by
  have hg := hc.gear
  have hs := hc.speed
  unfold Car.next at h
  simp only at h
  generalize hG : (if c.clutch then 0 else c.gear) = g at h
  have hg5 : g < 5 := by split at hG <;> omega
  generalize throttle frame g i.fire c.rpm = r at h
  split at h
  · cases h
  · rename_i hr
    have hl := speedLimit_le r (by omega) g hg5
    generalize speedLimit r g = l at h hl
    cases h
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> dsimp only <;> repeat' split
    all_goals omega

theorem reach_mono {m : Nat} : ∀ {v w : Nat}, v ≤ w → reach v m ≤ reach w m := by
  induction m with
  | zero => intro _ _ _; exact Nat.le_refl _
  | succ m ih =>
    intro v w h
    simp only [reach]
    have := ih (v := min (v + 2) 255) (w := min (w + 2) 255) (by omega)
    omega

/-- **Pruning.**  Whoever finishes within `m` steps covers the missing distance, which is at most
`reach speed m`. -/
theorem CanFinish.within_reach {m : Nat} : ∀ {ph : Nat} {c : Car} {d : Nat},
    c.Ok → CanFinish ph m c d → finishDist ≤ d + reach c.speed m := by
  induction m with
  | zero => intro _ _ _ _ h; exact h.elim
  | succ m ih =>
    intro ph c d hc h
    simp only [reach]
    rcases h with h | ⟨i, c', hn, h⟩
    · omega
    · have hb := Car.next_bounds hc hn
      have := ih hb.1 h
      have hmono := reach_mono (m := m) hb.2
      omega
theorem reach_cap (m : Nat) : ∀ v, 254 ≤ v → v ≤ 255 → reach v m ≤ m * 255 := by
  induction m with
  | zero => intro _ _ _; simp [reach]
  | succ m ih =>
    intro v h1 h2
    have := ih (min (v + 2) 255) (by omega) (by omega)
    simp only [reach]; omega

theorem reach_le_reachFast (m : Nat) : ∀ v, v ≤ 255 → reach v m ≤ reachFast v m := by
  induction m with
  | zero => intro v _; simp [reach]
  | succ m ih =>
    intro v hv
    simp only [reach]
    by_cases hbig : 254 ≤ v
    · have h1 := reach_cap m (min (v + 2) 255) (by omega) (by omega)
      unfold reachFast
      split
      · have : m = 0 := by omega
        subst this; simp [reach]
      · have : (256 - v) / 2 = 0 ∨ (256 - v) / 2 = 1 := by omega
        rcases this with h | h <;> simp only [h] <;> omega
    · have hmin : min (v + 2) 255 = v + 2 := by omega
      have h1 := ih (v + 2) (by omega)
      rw [hmin]
      refine Nat.le_trans (Nat.add_le_add_left h1 v) ?_
      unfold reachFast
      by_cases hsmall : v + 2 * (m + 1) ≤ 257
      · rw [ite_eq_left hsmall, ite_eq_left (by omega)]
        have e1 : v + 2 + m - 1 = v + m + 1 := by omega
        have e2 : v + (m + 1) - 1 = v + m := by omega
        rw [e1, e2]
        grind
      · rw [ite_eq_right hsmall, ite_eq_right (by omega)]
        obtain ⟨q, hq⟩ : ∃ q, (256 - v) / 2 = q + 1 := ⟨(256 - v) / 2 - 1, by omega⟩
        have hq' : (256 - (v + 2)) / 2 = q := by omega
        obtain ⟨t, rfl⟩ : ∃ t, m = q + t := ⟨m - q, by omega⟩
        simp only [hq, hq']
        have e1 : v + 2 + q - 1 = v + q + 1 := by omega
        have e2 : v + (q + 1) - 1 = v + q := by omega
        have e3 : q + t - q = t := by omega
        have e4 : q + t + 1 - (q + 1) = t := by omega
        rw [e1, e2, e3, e4]
        grind

/-! ### The layers of a certificate -/

/-- Car `c` at distance `d` is covered by one of the first `n` entries of the layer: same car, and
the entry's distance is at least `d`. -/
def Covered (n layer : Nat) (c : Car) (d : Nat) : Prop :=
  ∃ i, i < n ∧ carOf (entryAt layer i) = c ∧ d ≤ distOf (entryAt layer i)

/-- Nothing covered by the layer can finish within `m` timed steps. -/
def LayerBound (ph m n layer : Nat) : Prop :=
  ∀ c d, c.Ok → Covered n layer c d → ¬ CanFinish ph m c d

theorem sameCar_eq {a b : Car} (h : sameCar a b = true) : a = b := by
  cases a; cases b
  simp only [sameCar, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have h1 := Nat.eq_of_beq_eq_true h1
  have h2 := Nat.eq_of_beq_eq_true h2
  have h3 := Nat.eq_of_beq_eq_true h3
  simp_all

theorem checkMove_sound {ph m nextN next d idx : Nat} {o : Option Car} {c' : Car}
    (h : checkMove m nextN next d idx o = true) (hb : LayerBound ph m nextN next)
    (ho : o = some c') (hc : c'.Ok) : ¬ CanFinish ph m c' d := by
  subst ho
  simp only [checkMove] at h
  cases hidx : Nat.beq idx 1023 with
  | true =>
    rw [hidx, Bool.cond_true] at h
    have h := Nat.le_of_ble_eq_true h
    intro hf
    have h1 := hf.within_reach hc
    have h2 := reach_le_reachFast m c'.speed hc.speed
    omega
  | false =>
    rw [hidx, Bool.cond_false, Bool.and_eq_true, Bool.and_eq_true] at h
    exact hb c' d hc ⟨idx, Nat.le_of_ble_eq_true h.1.1, sameCar_eq h.1.2, Nat.le_of_ble_eq_true h.2⟩

theorem entryAt_zero (layer : Nat) : entryAt layer 0 = layer % 0x2000000000000000000 := by
  simp [entryAt]

theorem entryAt_succ (layer i : Nat) :
    entryAt layer (i + 1) = entryAt (layer / 0x2000000000000000000) i := by
  unfold entryAt
  rw [show (0x2000000000000000000 : Nat) = 2 ^ 73 from rfl, ← Nat.shiftRight_eq_div_pow,
    ← Nat.shiftRight_add, show 73 * (i + 1) = 73 + 73 * i by omega]

theorem checkEntries_entry {frame m nextN next : Nat} (n : Nat) : ∀ {layer : Nat},
    checkEntries frame m nextN next n layer = true →
    ∀ i, i < n → checkEntry frame m nextN next (entryAt layer i) = true := by
  induction n with
  | zero => intro _ _ i hi; omega
  | succ n ih =>
    intro layer h i hi
    rw [checkEntries, Bool.and_eq_true] at h
    cases i with
    | zero => rw [entryAt_zero]; exact h.1
    | succ i => rw [entryAt_succ]; exact ih h.2 i (by omega)

/-- **An accepted layer is a real bound.** -/
theorem LayerBound.step {ph m n layer nextN next : Nat}
    (h : checkEntries (2 * ph) m nextN next n layer = true)
    (hb : LayerBound ((ph + 1) % 8) m nextN next) : LayerBound ph (m + 1) n layer := by
  rintro c d hc ⟨i, hi, hcar, hd⟩ hf
  have he := checkEntries_entry n h i hi
  have hf := hf.more_distance hd
  simp only [checkEntry, Bool.and_eq_true, hcar] at he
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := he
  have h0 := Nat.le_of_ble_eq_true h0
  rcases hf with hf | ⟨inp, c', hn, hf⟩
  · omega
  · have hc' := (Car.next_bounds hc hn).1
    rcases inp with ⟨fire, left⟩
    cases fire <;> cases left
    · exact checkMove_sound h1 hb hn hc' hf
    · exact checkMove_sound h2 hb hn hc' hf
    · exact checkMove_sound h3 hb hn hc' hf
    · exact checkMove_sound h4 hb hn hc' hf

/-- The empty layer bounds nothing, so it may end a certificate. -/
theorem LayerBound.empty (ph m layer : Nat) : LayerBound ph m 0 layer := by
  rintro _ _ _ ⟨i, hi, _⟩; omega

theorem hasCar_covered {c : Car} (n : Nat) : ∀ {layer : Nat}, hasCar c n layer = true →
    Covered n layer c 0 := by
  induction n with
  | zero => intro _ h; cases h
  | succ n ih =>
    intro layer h
    rw [hasCar, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, by omega, by rw [entryAt_zero]; exact sameCar_eq h, Nat.zero_le _⟩
    · obtain ⟨i, hi, hc, _⟩ := ih h
      exact ⟨i + 1, by omega, by rw [entryAt_succ]; exact hc, Nat.zero_le _⟩

/-- What a whole certificate proves: if the clock starts in phase `ph`, no legal start position leads
to a finish within `m` timed steps. -/
def NoFinishWithin (ph m : Nat) : Prop := ∀ c, c ∈ startCars → ¬ CanFinish ph m c 0

theorem noFinishWithin_of_layer {ph m n layer : Nat} (hs : hasStartCars n layer = true)
    (hb : LayerBound ph m n layer) : NoFinishWithin ph m := by
  intro c hc
  have h := hasCar_covered n (List.all_eq_true.mp hs c hc)
  have ok : ∀ c, c ∈ startCars → c.gear ≤ 4 ∧ c.speed ≤ 255 := by decide
  exact hb c 0 ⟨(ok c hc).1, (ok c hc).2⟩ h

end Dragster
