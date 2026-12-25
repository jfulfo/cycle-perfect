import DK.Move
/-!
# The five parts of `Movement`, from the checked tables
-/
namespace DK.Row
open DK.Ex

theorem stoJ : (LJ.all fun p => conSto TJ p.A.sto) = true := by decide +kernel
theorem stoR : (LR.all fun p => conSto TR p.A.sto) = true := by decide +kernel
theorem cellsJ : cellsOk TJ = true := by decide +kernel
theorem cellsR : cellsOk TR = true := by decide +kernel
theorem plainJ : (EsJ.all fun e => e.2.sto.all (fun p => p.2.lowE) && (e.2.stk.all V.lowE && allF noE e.2.f)) = true := by decide +kernel
theorem plainR : (EsR.all fun e => e.2.sto.all (fun p => p.2.lowE) && (e.2.stk.all V.lowE && allF noE e.2.f)) = true := by decide +kernel

/-- the cells of the other properties: lives, bonus flag, timer, hit record -/
def Rest (r r' : Ram) : Prop := ∀ a ∈ restL, r' a = r a
theorem Rest.mv {v f} {r r' : Ram} (h : Rest r r') (hr : Tm f r ∧ Ph v r ∧ NoHit r) : Tm f r' ∧ Ph v r' ∧ NoHit r' := by
  obtain ⟨⟨t1, t2, t3, t4, t5⟩, ⟨p1, p2⟩, h1, h2⟩ := hr
  have g := fun a ha => h a ha
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [g 0x62B1 (by decide)]; exact t1
  · rw [g 0x62B4 (by decide)]; exact t2
  · rw [g 0x6386 (by decide)]; exact t3
  · rw [g 0x6387 (by decide)]; exact t4
  · rw [g 0x62B3 (by decide)]; exact t5
  · rw [g 0x6228 (by decide)]; exact p1
  · rw [g 0x622D (by decide)]; exact p2
  · rw [g 0x6350 (by decide)]; exact h1
  · rw [g 0x6345 (by decide)]; exact h2
theorem rest_cell {a} (h : a ∈ restL) : a ∈ cellL := List.mem_append_right _ h
theorem rest_val {N : Nat} {r : Ram} {a} (hc : clean N = true) (ha : a ∈ restL) : Val N r a := by
  intro h; have := Nat.eq_of_beq_eq_true (List.all_eq_true.1 hc a ha); omega
theorem rest_ok {N N1 : Nat} {r r1 : Ram} (hc : clean N = true) (hR : Rel N1 r r1) (h : (restL.all fun a => same N N1 a) = true) : Rest r r1 :=
  fun a ha => same_ok (rest_val hc ha) hR (rest_cell ha) (List.all_eq_true.1 h a ha)

theorem inR_ok {N : Nat} {r : Ram} {a lo hi : Nat} (hv : Val N r a) (h : inR (val N a) lo hi = true) : lo ≤ r a ∧ r a ≤ hi := by
  simp only [inR, Bool.and_eq_true] at h
  have h1 := Nat.le_of_ble_eq_true h.1; have h2 := Nat.le_of_ble_eq_true h.2
  have := hv (by omega); omega
theorem touching_ok {N : Nat} {r : Ram} (hx : Val N r 0x6203) (hy : Val N r 0x6205) (h : touching N = true) : Touch r := by
  unfold touching at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  have mk : ∀ {a b c d : Nat}, [(0x6203, a, b), (0x6205, c, d)] ∈ squareCases → (a ≤ r 0x6203 ∧ r 0x6203 ≤ b) → (c ≤ r 0x6205 ∧ r 0x6205 ≤ d) → Touch r := by
    intro a b c d hm h1 h2
    refine ⟨_, hm, fun q hq => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact h1
    · exact h2
  rcases h.1 with h1 | h1 | h1 | h1 <;> rcases h.2 with h2 | h2 <;> exact mk (by decide) (inR_ok hx h1) (inR_ok hy h2)

theorem hamEnd_ok {N N1 : Nat} {r r1 : Ram} {k : Nat} (hk : k < 2) (hN : Knows N r) (hR : Rel N1 r r1) (hr : HamN N r k) (h : hamEnd N N1 k = true) : HamE r1 k := by
  have m := fun i hi => (ham_mem k hk i hi).1
  have v1 := fun i hi => hR.v (mv_cell (m i hi))
  have m0 : hamA k ∈ moveL := m 0 (by decide)
  have sm : ([0, 3, 5, 9, 10].all fun i => same N N1 (hamA k + i)) = true →
      r1 (hamA k) = r (hamA k) ∧ r1 (hamA k + 3) = r (hamA k + 3) ∧ r1 (hamA k + 5) = r (hamA k + 5) ∧ r1 (hamA k + 9) = r (hamA k + 9) ∧ r1 (hamA k + 10) = r (hamA k + 10) := by
    intro h
    have g := fun i hi hm => same_ok (hN.v (m i hm)) hR (mv_cell (m i hm)) (List.all_eq_true.1 h i hi)
    exact ⟨g 0 (by decide) (by decide), g 3 (by decide) (by decide), g 5 (by decide) (by decide), g 9 (by decide) (by decide), g 10 (by decide) (by decide)⟩
  unfold hamEnd at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2, h3, h4⟩
  · have e1 := (v1 1 (by decide)).is h1
    refine ⟨.inl e1, fun _ => ?_, fun h => by omega⟩
    rcases h2 with h2 | ⟨h2, h3⟩
    · exact .inl ((hR.v (mv_cell m0)).is h2)
    · obtain ⟨g0, g3, g5, g9, g10⟩ := sm h3
      rw [g0, g3, g5, g9, g10]; exact hr.1 ((hN.v (m 1 (by decide))).is h2)
  · have e1 := (v1 1 (by decide)).is h1
    refine ⟨.inr e1, fun h => by omega, fun _ => ?_⟩
    rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact .inl ⟨(v1 10 (by decide)).is h2, inR_ok (v1 5 (by decide)) h3⟩
    · exact .inr ⟨(v1 10 (by decide)).is h2, inR_ok (v1 5 (by decide)) h3⟩
  · have e1 := (v1 1 (by decide)).is h1
    obtain ⟨g0, g3, g5, g9, g10⟩ := sm h4
    refine ⟨.inr e1, fun h => by omega, fun _ => ?_⟩
    have := hr.2 (by rw [Nat.eq_of_beq_eq_true h3]; decide) ((hN.v (m 1 (by decide))).is h2)
    rw [g5, g10]; exact this

theorem rS_bit : ∀ j, j < 8 → ∀ r : Ram, (∀ i, i < 8 → r (0x6292 + i) ≤ 1) → r (0x6292 + j) = 1 → rS r / 2 ^ j % 2 = 1 := by
  intro j hj r h h1
  have h0 := h 0 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide); have h4 := h 4 (by decide)
  have h5 := h 5 (by decide); have h6 := h 6 (by decide); have h7 := h 7 (by decide); have h8 := h 1 (by decide)
  simp only [Nat.reduceAdd] at h0 h2 h3 h4 h5 h6 h7 h8
  unfold rS
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j
  all_goals first | omega | (simp only [Nat.reduceAdd, Nat.reducePow] at h1 ⊢; omega)
theorem took_ok {N N1 j : Nat} {r r1 : Ram} (hN : Knows N r) (hR : Rel N1 r r1) (hr : Riv r) (h : took N N1 j = true) :
    j < 8 ∧ r (0x6292 + j) = 1 ∧ Riv r1 ∧ rS r1 = rS r - 2 ^ j := by
  unfold took at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hj, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hj := blt_iff.1 hj
  have e1 := (hN.v (flag_mem j hj).2).is h1
  have e2 := (hR.v (mv_cell (flag_mem j hj).2)).is h2
  have e3 := (hR.v (mv_cell (tile_mem j hj 0 (by decide)).2)).is h3
  have e4 := (hR.v (mv_cell (tile_mem j hj 1 (by decide)).2)).is h4
  have e5 := (hR.v (mv_cell (tile_mem j hj 2 (by decide)).2)).is h5
  have h6 := Nat.le_of_ble_eq_true h6
  have h7 := Nat.eq_of_beq_eq_true h7
  have c1 := hN 0x6290 (by decide) (by omega)
  have c2 := hR.known (a := 0x6290) (by decide) (by omega)
  have ot : ∀ a ∈ rivL, a ≠ 0x6290 → a ∉ rivCells j → r1 a = r a := by
    intro a ha hn hc
    have := List.all_eq_true.1 h8 a ha
    simp only [Bool.or_eq_true, List.any_eq_true] at this
    rcases this with h | h | ⟨b, hb, h⟩
    · exact same_ok (hN.v (riv_mem a ha)) hR (mv_cell (riv_mem a ha)) h
    · exact absurd (Nat.eq_of_beq_eq_true h) hn
    · exact absurd (Nat.eq_of_beq_eq_true h ▸ hb) hc
  have fl : ∀ i, i < 8 → r1 (0x6292 + i) = if i = j then 0 else r (0x6292 + i) := by
    intro i hi
    split
    · rename_i h; rw [h]; exact e2
    · rename_i h; exact ot _ (flag_mem i hi).1 (by omega) (riv_other i hi j hj h).1
  have hf := hr.flag
  refine ⟨hj, e1, ⟨fun i hi => ?_, fun i hi k hk => ?_, ?_⟩, ?_⟩
  · rw [fl i hi]; split
    · decide
    · exact hf i hi
  · by_cases h : i = j
    · rw [h, e2]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · exact e3
      · exact e4
      · exact e5
    · rw [ot _ (tile_mem i hi k hk).1 (tile_ne i hi k hk) ((riv_other i hi j hj h).2 k hk), fl i hi, if_neg h]; exact hr.tile i hi k hk
  all_goals
    have hc := hr.cnt
    have f0 := fl 0 (by decide); have f1 := fl 1 (by decide); have f2 := fl 2 (by decide); have f3 := fl 3 (by decide)
    have f4 := fl 4 (by decide); have f5 := fl 5 (by decide); have f6 := fl 6 (by decide); have f7 := fl 7 (by decide)
    try unfold rS
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j
    all_goals first | omega | (simp at f0 f1 f2 f3 f4 f5 f6 f7 e1 ⊢; omega)

section
variable {DD HH : Nat} {GG GL FF : Tab}
theorem finR_ok (hd : Dist DD HH) {f N w k : Nat} {q : Nat → Nat → Nat → Bool} {r r1 : Ram} (hi : In DD HH GG GL FF f r q N w k) {K : Kn} {A : AS}
    (hR : Rel (upd (know rom TR K) K.1 A.sto) r r1) (hc : clean N = true) (h : finR DD q N w k K A = true) : M6 DD HH GG GL FF f r1 ∧ Rest r r1 := by
  unfold finR at h
  rw [force_eq] at h
  generalize upd (know rom TR K) K.1 A.sto = N1 at h hR
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hv : ∀ a ∈ moveL, Val N1 r1 a := fun a ha => hR.v (mv_cell ha)
  have late := hi.late
  have go : ∀ {w' k'}, Riv r1 → Time HH (rS r1) (f + 1) w' k' →
      (is N1 0x6200 0 || (is N1 0x6200 1 && (touching N1 || (holds N1 && q (fresh N1) w' k')))) = true → M6 DD HH GG GL FF f r1 := by
    intro w' k' g1 g2 g3
    refine ⟨late, g1, hd.pos g2 late, fun i hk => ?_, ?_⟩
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact hamEnd_ok hk hi.knows hR (hi.ham 0 hk) h2
      · exact hamEnd_ok hk hi.knows hR (hi.ham 1 hk) h3
    · simp only [Bool.or_eq_true, Bool.and_eq_true] at g3
      rcases g3 with g3 | ⟨_, g3 | ⟨g3, g4⟩⟩
      · exact .inl ((hv _ (by decide)).is g3)
      · exact .inr (.inl (touching_ok (hv _ (by decide)) (hv _ (by decide)) g3))
      · exact .inr (.inr ⟨holds_ok hv g3, _, _, _, hR.fresh, g2, hi.good _ _ _ g4⟩)
  refine ⟨?_, rest_ok hc hR h1⟩
  cases hs : rivL.all (same N N1)
  · simp only [hs, cond, force_eq, Bool.and_eq_true] at h4
    obtain ⟨h5, h6, h7⟩ := h4
    obtain ⟨g1, g2, g3, g4⟩ := took_ok hi.knows hR hi.riv h5
    obtain ⟨j, hj, ht⟩ := hi.time
    refine go g3 ?_ h7
    rw [g4]
    exact hd.event ⟨j, hj, by omega⟩ hi.riv.bounds.2.1 g1 (rS_bit _ g1 r hi.riv.flag g2) h6
  · simp only [hs, cond, force_eq] at h4
    obtain ⟨g1, g2⟩ := hi.riv.of (r := r) (r' := r1) fun a ha => same_ok (hi.knows.v (riv_mem a ha)) hR (mv_cell (riv_mem a ha)) (List.all_eq_true.1 hs a ha)
    obtain ⟨j, hj, ht⟩ := hi.time
    exact go g1 (by rw [g2]; exact ⟨j, hj, by omega⟩) h4

theorem hamJ_ok {N N1 : Nat} {r r1 : Ram} {k : Nat} (hk : k < 2) (hN : Knows N r) (hR : Rel N1 r r1) (hr : HamN N r k)
    (hs : (hamL.all fun a => same N N1 a) = true) (h : hamJ N N1 k = true) : HamN (fresh N1) r1 k := by
  have m := fun i hi => ham_mem k hk i hi
  have g : ∀ i ∈ [0, 1, 3, 5, 9, 10], i ≠ 1 → r1 (hamA k + i) = r (hamA k + i) := fun i hi hn =>
    same_ok (hN.v (m i hi).1) hR (mv_cell (m i hi).1) (List.all_eq_true.1 hs _ ((m i hi).2 hn))
  have g0 : r1 (hamA k) = r (hamA k) := g 0 (by decide) (by decide)
  have g3 := g 3 (by decide) (by decide); have g5 := g 5 (by decide) (by decide); have g9 := g 9 (by decide) (by decide); have g10 := g 10 (by decide) (by decide)
  have c1 := mv_cell (m 1 (by decide)).1
  have c10 := mv_cell (m 10 (by decide)).1
  have fk : 256 ≤ val N1 (hamA k + 10) → ¬ val (fresh N1) (hamA k + 10) < 256 := fun h => by have := fresh_known c10 h; omega
  unfold hamJ at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have g1 := same_ok (hN.v (m 1 (by decide)).1) hR c1 h1
    refine ⟨?_, fun h3 => ?_⟩
    · unfold Free; rw [g0, g1, g3, g5, g9, g10]; exact hr.1
    · rcases h2 with h2 | h2
      · exact absurd h3 (fk (Nat.le_of_ble_eq_true h2))
      · unfold Low; rw [g1, g5, g10]; exact hr.2 (blt_iff.1 h2)
  · have e1 := (hR.v c1).is h1
    exact ⟨fun h => by omega, fun h3 => absurd h3 (fk (Nat.le_of_ble_eq_true h2))⟩
theorem endJ_ok {f N w k : Nat} {q : Nat → Nat → Nat → Bool} {p : Nat → Bool} {r r1 : Ram} (hi : In DD HH GG GL FF f r q N w k) {K : Kn} {A : AS}
    (hR : Rel (upd (know rom TJ K) K.1 A.sto) r r1) (hc : clean N = true) (h : endJ p N K A = true) :
    ∃ N', In DD HH GG GL FF f r1 q N' w k ∧ p N' = true ∧ Rest r r1 := by
  unfold endJ at h
  rw [force_eq] at h
  generalize upd (know rom TJ K) K.1 A.sto = N1 at h hR
  simp only [Bool.and_eq_true, force_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨g1, g2⟩ := hi.riv.of (r := r) (r' := r1) fun a ha => same_ok (hi.knows.v (riv_mem a ha)) hR (mv_cell (riv_mem a ha)) (List.all_eq_true.1 h2 a ha)
  refine ⟨fresh N1, ⟨hi.good, hi.late, g1, by rw [g2]; exact hi.left, fun i hk => ?_, hR.fresh, by rw [g2]; exact hi.time⟩, h6, rest_ok hc hR h1⟩
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · exact hamJ_ok hk hi.knows hR (hi.ham 0 hk) h3 h4
  · exact hamJ_ok hk hi.knows hR (hi.ham 1 hk) h3 h5

theorem At.with {R T s0 A s} {P Q : Ram → Prop} (h : At R T s0 P A s) (hq : Q s.m.ram) : At R T s0 Q A s := by
  obtain ⟨ρ, h1, h2, h3, _⟩ := h; exact ⟨ρ, h1, h2, h3, hq⟩
theorem At.prop {R T s0 A s} {P : Ram → Prop} (h : At R T s0 P A s) : P s.m.ram := by obtain ⟨ρ, _, _, _, h⟩ := h; exact h
/-- one of the cases covers the memory -/
theorem pick {f w k N : Nat} {q : Nat → Nat → Nat → Bool} {r : Ram} (hi : In DD HH GG GL FF f r q N w k) {g : Nat → List Nat} (hg : Cov g r) {p : Nat → Bool}
    (h : ((g N).all fun N => force N fun N => clean N && p N) = true) : ∃ N', In DD HH GG GL FF f r q N' w k ∧ clean N' = true ∧ p N' = true := by
  obtain ⟨N', h1, h2, h3⟩ := hg N hi.knows
  have h4 := List.all_eq_true.1 h N' h1
  rw [force_eq, Bool.and_eq_true] at h4
  exact ⟨N', ⟨hi.good, hi.late, hi.riv, hi.left, fun i hk => (hi.ham i hk).grow hk h3, h2, hi.time⟩, h4.1, h4.2⟩

/-- RIVET CODE -/
theorem rivetCode (hd : Dist DD HH) {p : Parts} (hR : p.tR = TR) (hE : p.E2.T = Seg.E2.T) : RivetCode p rom (M DD HH GG GL FF) := by
  intro v f s0 s n hs hK
  rw [hR] at hs
  obtain ⟨⟨q, N, w, k, hi, hrun⟩, hm⟩ := At.prop hs
  obtain ⟨N', hi, hc, h⟩ := pick hi (splitR_ok hi.riv hi.left) hrun
  refine chain_row chainR cellsR stoR plainR (i := 0) (by decide) startR hc h hs hi.knows ?_
  intro K A e j s' hj hf hg he hp hr ha
  obtain ⟨h1, h2⟩ := finR_ok hd hi hr hc hf
  rw [List.mem_singleton.1 he] at ha
  refine hK _ (List.mem_singleton.2 rfl) j hj s' ?_
  rw [hE]
  exact At.with ha ⟨h1, h2.mv hm⟩

/-- MOVEMENT CODE -/
theorem moveCode {p : Parts} (h1 : p.tJ = TJ) (h2 : p.tJ1 = Seg.J1.T) (h3 : p.E1.T = Seg.E1.T) (h4 : p.K3.T = Seg.K3.T) (h5 : p.K1.T = Seg.K1.T) :
    MoveCode p rom (M DD HH GG GL FF) where
  J := by
    intro v f s0 s n hs hK
    rw [h1] at hs
    obtain ⟨⟨q, N, w, k, hi, hh, hrun⟩, hm⟩ := At.prop hs
    have hcov : Cov (splitAll [splitW, splitJ]) s.m.ram := by
      refine splitAll_ok fun g hg => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact splitW_ok hh
      · exact splitJ_ok hi.riv fun i hk => (hi.ham i hk).1
    obtain ⟨N', hi, hc, h⟩ := pick hi hcov hrun
    refine chain_row chainJ cellsJ stoJ plainJ (i := 0) (by decide) startJ hc h hs hi.knows ?_
    intro K A e j s' hj hf hg he hp hr ha
    simp only [EsJ, List.mem_cons, List.not_mem_nil, or_false] at he
    unfold finJ at hf
    rcases he with rfl | rfl | rfl
    · rw [show Nat.beq A.pc 0x2853 = false by rw [hp]; decide] at hf
      obtain ⟨N2, g1, g2, g3⟩ := endJ_ok hi hr hc hf
      refine hK _ (List.mem_cons_self ..) j hj s' ?_
      rw [h3]; exact At.with ha ⟨⟨_, _, _, _, g1, g2⟩, g3.mv hm⟩
    · rw [show Nat.beq A.pc 0x2853 = false by rw [hp]; decide] at hf
      obtain ⟨N2, g1, g2, g3⟩ := endJ_ok hi hr hc hf
      refine hK _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) j hj s' ?_
      rw [h4]; exact At.with ha ⟨⟨_, _, _, _, g1, g2⟩, g3.mv hm⟩
    · rw [show Nat.beq A.pc 0x2853 = true by rw [hp]; decide] at hf
      obtain ⟨N2, g1, g2, g3⟩ := endJ_ok hi hr hc hf
      refine hK _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))) j hj s' ?_
      rw [h5]; exact At.with ha ⟨⟨_, _, _, _, g1, g2⟩, g3.mv hm⟩
  J1 := by
    intro v f s0 s n hs hK
    rw [h2] at hs
    obtain ⟨⟨q, N, w, k, hi, hrun⟩, hm⟩ := At.prop hs
    unfold runJ1 at hrun
    obtain ⟨hc, h⟩ := Bool.and_eq_true_iff.1 hrun
    refine chain_row chainJ cellsJ stoJ plainJ (i := 24) (by decide) startJ1 hc h hs hi.knows ?_
    intro K A e j s' hj hf hg he hp hr ha
    obtain ⟨hf1, hf⟩ := Bool.and_eq_true_iff.1 hf
    simp only [EsJ, List.mem_cons, List.not_mem_nil, or_false] at he
    obtain ⟨N2, g1, g2, g3⟩ := endJ_ok hi hr hc hf
    rcases he with rfl | rfl | rfl
    · refine hK _ (List.mem_cons_self ..) j hj s' ?_
      rw [h3]; exact At.with ha ⟨⟨_, _, _, _, g1, g2⟩, g3.mv hm⟩
    · refine hK _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)) j hj s' ?_
      rw [h4]; exact At.with ha ⟨⟨_, _, _, _, g1, g2⟩, g3.mv hm⟩
    · rw [show Nat.beq A.pc 0x2853 = true by rw [hp]; decide] at hf1; cases hf1

theorem moveL_cell : ∀ a ∈ moveL, moveCell a = true := by decide +kernel
/-- MOVE FRAME, DISTANCE BOUND, HAMMER -/
theorem moveFrame (ht : Tables DD HH GG GL FF) : MoveFrame (M DD HH GG GL FF) where
  own := by
    intro i f r r' h hr
    have h' : ∀ a ∈ moveL, r' a = r a := fun a ha => (h a (moveL_cell a ha)).symm
    unfold M at hr ⊢
    split at hr
    · obtain ⟨q, N, w, k, h1, h2⟩ := hr; exact ⟨q, N, w, k, h1.of h', h2⟩
    · obtain ⟨q, N, w, k, h1, h2⟩ := hr; exact ⟨q, N, w, k, h1.of h', h2⟩
    · exact hr.of (fun a ha _ => h' a ha) (.inl (h' _ (by decide)))
    · obtain ⟨q, N, w, k, h1, h2, h3⟩ := hr; exact ⟨q, N, w, k, h1.of h', h2.of h', h3⟩
  dead := fun f r r' h1 h2 h3 => M6.of (fun a ha hn => (h2 a (moveL_cell a ha) hn).symm) (.inr h3) h1
  tick := fun f r h1 h2 h3 h4 => tick ht h1 h2 h3 h4
theorem distanceBound : DistanceBound (M DD HH GG GL FF) where
  rivets := fun f r h => ⟨h.riv.bounds.2.2 h.left, h.riv.bounds.1⟩
  late := fun f r h => h.late
theorem hammerLow : HammerLow (M DD HH GG GL FF) := by
  intro f r h
  have key : ∀ b, (r (b + 1) = 0 ∨ r (b + 1) = 1) → (r (b + 1) = 1 → (r (b + 10) = 3 ∧ 0x5A ≤ r (b + 5) ∧ r (b + 5) ≤ 255) ∨ (r (b + 10) = 6 ∧ 0x6A ≤ r (b + 5) ∧ r (b + 5) ≤ 255)) →
      ∃ c ∈ ([[(b + 1, 0, 0)], [(b + 1, 1, 1), (b + 5, 0x5A, 255), (b + 10, 3, 3)], [(b + 1, 1, 1), (b + 5, 0x6A, 255), (b + 10, 6, 6)]] : List Case), inCase c r := by
    intro b h1 h2
    rcases h1 with h1 | h1
    · exact ⟨_, List.mem_cons_self .., fun q hq => by rw [List.mem_singleton.1 hq]; simp only [h1]; decide⟩
    · rcases h2 h1 with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩
      · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), fun q hq => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> simp only <;> omega
      · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)), fun q hq => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> simp only <;> omega
  have h0 := h.ham 0 (by decide)
  have h1 := h.ham 1 (by decide)
  obtain ⟨c, hc, h2⟩ := key 0x6680 h0.1 h0.2.2
  obtain ⟨d, hd, h3⟩ := key 0x6690 h1.1 h1.2.2
  refine ⟨c ++ d, List.mem_flatMap.2 ⟨c, hc, List.mem_map.2 ⟨d, hd, rfl⟩⟩, fun q hq => ?_⟩
  rcases List.mem_append.1 hq with hq | hq
  · exact h2 q hq
  · exact h3 q hq
/-- ALL FIVE PARTS, from the checked tables -/
theorem movement (ht : Tables DD HH GG GL FF) {p : Parts} (h1 : p.tJ = TJ) (h2 : p.tJ1 = Seg.J1.T) (h3 : p.E1.T = Seg.E1.T) (h4 : p.K3.T = Seg.K3.T) (h5 : p.K1.T = Seg.K1.T)
    (h6 : p.tR = TR) (h7 : p.E2.T = Seg.E2.T) : Movement p rom (M DD HH GG GL FF) :=
  ⟨moveFrame ht, distanceBound, hammerLow, moveCode h1 h2 h3 h4 h5, rivetCode ht.dist h6 h7⟩
end
end DK.Row
