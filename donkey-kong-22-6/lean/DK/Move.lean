import DK.Rows
/-!
# The property `M` of the movement, and its soundness

`M 0 f r`: before play frame `f` the memory `r` fits a row for which the calculation of one frame succeeds.  `Tables` is what has to be checked about
the tables of rows, flights and distances; everything else in this file is proved from it by the kernel.
-/
namespace DK.Row
open DK.Ex

/-! ### Values -/
def Val (N : Nat) (r : Nat → Nat) (a : Nat) : Prop := 256 ≤ val N a → r a + 256 = val N a
theorem Knows.v {N r} (h : Knows N r) {a} (ha : a ∈ moveL) : Val N r a := h a ha
theorem Rel.v {N r0 r} (h : Rel N r0 r) {a} (ha : a ∈ cellL) : Val N r a := h.known ha
theorem Val.is {N r a v} (h : Val N r a) (hi : is N a v = true) : r a = v := by
  have e := Nat.eq_of_beq_eq_true hi
  have := h (by omega); omega
theorem Val.eq {N r a} (h : Val N r a) (hk : 256 ≤ val N a) : r a = val N a - 256 := by have := h hk; omega
theorem mv_cell {a} (h : a ∈ moveL) : a ∈ cellL := List.mem_append_left _ h
theorem same_ok {N N1 r0 r a} (hK : Val N r0 a) (hR : Rel N1 r0 r) (ha : a ∈ cellL) (h : same N N1 a = true) : r a = r0 a := by
  unfold same at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact hR.keep ha (Nat.eq_of_beq_eq_true h)
  · have h1 := Nat.le_of_ble_eq_true h.1
    have h2 := Nat.eq_of_beq_eq_true h.2
    have h3 := hR.known ha h1
    have h4 := hK (by omega)
    omega

/-- `fresh` forgets only what is not known -/
theorem fresh_val {N a : Nat} (ha : a ∈ cellL) : val (fresh N) a = val N a ∨ (val N a = 1 ∧ val (fresh N) a = 0) := by
  have key : ∀ (l : List Nat) (n : Nat), (∀ b ∈ l, b ∈ cellL) → (val n a = val N a ∨ (val N a = 1 ∧ val n a = 0)) →
      (val (l.foldl (fun n a => bif Nat.beq (fld n (slot a)) 1 then setF n (slot a) 0 else n) n) a = val N a ∨
        (val N a = 1 ∧ val (l.foldl (fun n a => bif Nat.beq (fld n (slot a)) 1 then setF n (slot a) 0 else n) n) a = 0)) := by
    intro l
    induction l with
    | nil => intro n _ h; exact h
    | cons b l ih =>
      intro n hl h
      refine ih _ (fun c hc => hl c (List.mem_cons_of_mem _ hc)) ?_
      show val (bif Nat.beq (fld n (slot b)) 1 then setF n (slot b) 0 else n) a = val N a ∨ val N a = 1 ∧ val (bif Nat.beq (fld n (slot b)) 1 then setF n (slot b) 0 else n) a = 0
      cases hb : Nat.beq (fld n (slot b)) 1
      · exact h
      · simp only [cond]
        unfold val at h ⊢
        rw [fld_set (by decide)]
        by_cases he : slot a = slot b
        · rw [if_pos he]
          have h1 := Nat.eq_of_beq_eq_true hb
          rw [← he] at h1
          rcases h with h | h
          · exact .inr ⟨by omega, rfl⟩
          · omega
        · rw [if_neg he]; exact h
  exact key cellL N (fun _ h => h) (.inl rfl)
theorem Rel.fresh {N r0 r} (h : Rel N r0 r) : Knows (fresh N) r := by
  intro a ha hk
  rcases fresh_val (N := N) (mv_cell ha) with h1 | h1
  · rw [h1] at hk ⊢; exact h.known (mv_cell ha) hk
  · omega
theorem fresh_known {N a} (ha : a ∈ cellL) (h : 256 ≤ val N a) : 256 ≤ val (fresh N) a := by
  rcases fresh_val (N := N) ha with h1 | h1 <;> omega

/-! ### Cases -/
def Grow (N N' : Nat) : Prop := ∀ a ∈ cellL, 256 ≤ val N a → 256 ≤ val N' a
theorem Grow.put {N N' a v} (h : Grow N N') (ha : a ∈ cellL) (hv : v < 256) : Grow N (put N' a v) := by
  intro b hb hk
  rw [val_put ha hb hv]; split
  · omega
  · exact h b hb hk
def Cov (g : Nat → List Nat) (r : Nat → Nat) : Prop := ∀ N, Knows N r → ∃ N' ∈ g N, Knows N' r ∧ Grow N N'
theorem Cov.id {N r} (h : Knows N r) : ∃ N' ∈ [N], Knows N' r ∧ Grow N N' := ⟨N, List.mem_singleton.2 rfl, h, fun _ _ h => h⟩
theorem splitAll_ok {r} : ∀ {l : List (Nat → List Nat)}, (∀ g ∈ l, Cov g r) → Cov (splitAll l) r
  | [], _ => fun N h => Cov.id h
  | g :: l, h => fun N hN => by
    obtain ⟨N1, h1, h2, h3⟩ := h g (List.mem_cons_self ..) N hN
    obtain ⟨N2, h4, h5, h6⟩ := splitAll_ok (fun g hg => h g (List.mem_cons_of_mem _ hg)) N1 h2
    exact ⟨N2, List.mem_flatMap.2 ⟨N1, h1, h4⟩, h5, fun a ha hk => h6 a ha (h3 a ha hk)⟩

/-- number whose bits are the rivets that are left -/
def rS (r : Nat → Nat) : Nat := r 0x6292 + 2 * r 0x6293 + 4 * r 0x6294 + 8 * r 0x6295 + 16 * r 0x6296 + 32 * r 0x6297 + 64 * r 0x6298 + 128 * r 0x6299
/-- flags, pictures and count of the rivets belong together -/
structure Riv (r : Nat → Nat) : Prop where
  flag : ∀ j, j < 8 → r (0x6292 + j) ≤ 1
  tile : ∀ j, j < 8 → ∀ k, k < 3 → r (tileA j + k) = tileV (r (0x6292 + j)) k
  cnt : r 0x6290 = r 0x6292 + r 0x6293 + r 0x6294 + r 0x6295 + r 0x6296 + r 0x6297 + r 0x6298 + r 0x6299
theorem flag_mem : ∀ j, j < 8 → 0x6292 + j ∈ rivL ∧ 0x6292 + j ∈ moveL := by decide +kernel
theorem tile_mem : ∀ j, j < 8 → ∀ k, k < 3 → tileA j + k ∈ rivL ∧ tileA j + k ∈ moveL := by decide +kernel
theorem riv_mem : ∀ a ∈ rivL, a ∈ moveL := by decide +kernel
theorem riv_other : ∀ i, i < 8 → ∀ j, j < 8 → i ≠ j → 0x6292 + i ∉ rivCells j ∧ ∀ k, k < 3 → tileA i + k ∉ rivCells j := by
  have key : ∀ i, i < 8 → ∀ j, j < 8 → i = j ∨ ((rivCells j).contains (0x6292 + i) = false ∧ ∀ k, k < 3 → (rivCells j).contains (tileA i + k) = false) := by decide +kernel
  intro i hi j hj hn
  obtain ⟨h1, h2⟩ := (key i hi j hj).resolve_left hn
  exact ⟨by simpa using h1, fun k hk => by simpa using h2 k hk⟩
theorem tile_ne : ∀ i, i < 8 → ∀ k, k < 3 → tileA i + k ≠ 0x6290 := by decide +kernel
theorem Riv.of {r r'} (h : ∀ a ∈ rivL, r' a = r a) (hr : Riv r) : Riv r' ∧ rS r' = rS r := by
  refine ⟨⟨fun j hj => ?_, fun j hj k hk => ?_, ?_⟩, ?_⟩
  · rw [h _ (flag_mem j hj).1]; exact hr.flag j hj
  · rw [h _ (flag_mem j hj).1, h _ (tile_mem j hj k hk).1]; exact hr.tile j hj k hk
  · rw [h 0x6290 (by decide), h 0x6292 (by decide), h 0x6293 (by decide), h 0x6294 (by decide), h 0x6295 (by decide), h 0x6296 (by decide), h 0x6297 (by decide), h 0x6298 (by decide), h 0x6299 (by decide)]
    exact hr.cnt
  · unfold rS
    rw [h 0x6292 (by decide), h 0x6293 (by decide), h 0x6294 (by decide), h 0x6295 (by decide), h 0x6296 (by decide), h 0x6297 (by decide), h 0x6298 (by decide), h 0x6299 (by decide)]
theorem Riv.bounds {r} (h : Riv r) : r 0x6290 ≤ 8 ∧ rS r < 256 ∧ (rS r ≠ 0 → 1 ≤ r 0x6290) := by
  have h0 := h.flag 0 (by decide); have h1 := h.flag 1 (by decide); have h2 := h.flag 2 (by decide); have h3 := h.flag 3 (by decide)
  have h4 := h.flag 4 (by decide); have h5 := h.flag 5 (by decide); have h6 := h.flag 6 (by decide); have h7 := h.flag 7 (by decide)
  have hc := h.cnt
  simp only [Nat.reduceAdd] at h0 h1 h2 h3 h4 h5 h6 h7
  unfold rS; omega

theorem tileV_lt (b k) : tileV b k < 256 := by
  unfold tileV
  cases Nat.beq b 0 <;> cases Nat.beq k 0 <;> cases Nat.beq k 1 <;> first | exact (by decide : 0x10 < 256) | exact (by decide : 0xB8 < 256) | exact (by decide : 0xB7 < 256)
theorem putRiv_ok {N r j b} (hN : Knows N r) (hr : Riv r) (hj : j < 8) (hb : r (0x6292 + j) = b) : Knows (putRiv N j b) r ∧ Grow N (putRiv N j b) := by
  have h1 := hr.flag j hj
  have hb1 : b < 256 := by omega
  have t : ∀ k, k < 3 → r (tileA j + k) = tileV b k := fun k hk => by rw [← hb]; exact hr.tile j hj k hk
  have m : ∀ k, k < 3 → tileA j + k ∈ cellL := fun k hk => mv_cell (tile_mem j hj k hk).2
  have m0 := mv_cell (flag_mem j hj).2
  exact ⟨(((hN.put m0 hb1 hb).put (m 0 (by decide)) (tileV_lt _ _) (t 0 (by decide))).put (m 1 (by decide)) (tileV_lt _ _) (t 1 (by decide))).put (m 2 (by decide)) (tileV_lt _ _) (t 2 (by decide)),
    (((Grow.put (fun _ _ h => h) m0 hb1).put (m 0 (by decide)) (tileV_lt _ _)).put (m 1 (by decide)) (tileV_lt _ _)).put (m 2 (by decide)) (tileV_lt _ _)⟩
theorem splitRiv_ok {r j} (hr : Riv r) (hj : j < 8) : Cov (splitRiv j) r := by
  intro N hN
  unfold splitRiv
  cases Nat.beq (val N (0x6292 + j)) 0
  · exact Cov.id hN
  · have := hr.flag j hj
    rcases (by omega : r (0x6292 + j) = 0 ∨ r (0x6292 + j) = 1) with h | h
    · exact ⟨_, List.mem_cons_self .., putRiv_ok hN hr hj h⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.2 rfl), putRiv_ok hN hr hj h⟩
theorem splitCnt_ok {r} (h1 : 1 ≤ r 0x6290) (h8 : r 0x6290 ≤ 8) : Cov splitCnt r := by
  intro N hN
  have hm : (0x6290 : Nat) ∈ cellL := by decide
  exact ⟨put N 0x6290 (r 0x6290 - 1 + 1), List.mem_map.2 ⟨r 0x6290 - 1, List.mem_range.2 (by omega), rfl⟩, hN.put hm (by omega) (by omega), Grow.put (fun _ _ h => h) hm (by omega)⟩
theorem nearRiv_lt {N j} (h : j ∈ nearRiv N) : j < 8 := by
  unfold nearRiv at h
  simp only at h
  generalize hs : (bif Nat.ble 0x3C (val N 0x6203 - 256) && Nat.ble (val N 0x6203 - 256) 0x5C then 0 else bif Nat.ble 0xA4 (val N 0x6203 - 256) && Nat.ble (val N 0x6203 - 256) 0xC4 then 1 else 8 : Nat) = s at h
  have h1 : s = 0 ∨ s = 1 ∨ s = 8 := by
    rw [← hs]
    cases Nat.ble 0x3C (val N 0x6203 - 256) && Nat.ble (val N 0x6203 - 256) 0x5C
    · cases Nat.ble 0xA4 (val N 0x6203 - 256) && Nat.ble (val N 0x6203 - 256) 0xC4
      · exact .inr (.inr rfl)
      · exact .inr (.inl rfl)
    · exact .inl rfl
  cases h2 : Nat.beq s 8
  · rw [h2] at h
    have h3 := Nat.ne_of_beq_eq_false h2
    simp only [cond, List.mem_filterMap, List.mem_range] at h
    obtain ⟨k, hk, h4⟩ := h
    split at h4
    · cases h4; omega
    · cases h4
  · rw [h2] at h; cases h
theorem bits3 : ∀ a b c : Bool, (bif a then 4 else 0) + ((bif b then 2 else 0) + bif c then 1 else 0) < 8 := by decide
theorem rivAt_lt (N) : rivAt N < 8 := bits3 _ _ _

/-! ### Hammers -/
/-- a hammer that is not in hand hangs where it hung, or has been used -/
def Free (r : Nat → Nat) (k : Nat) : Prop := r (hamA k + 1) = 0 →
  r (hamA k) = 0 ∨ (r (hamA k) = 1 ∧ r (hamA k + 3) = home k 0 ∧ r (hamA k + 5) = home k 1 ∧ r (hamA k + 9) = home k 2 ∧ r (hamA k + 10) = home k 3)
def Low (r : Nat → Nat) (k : Nat) : Prop := r (hamA k + 1) = 1 → (r (hamA k + 10) = 3 ∧ 0x5A ≤ r (hamA k + 5) ∧ r (hamA k + 5) ≤ 255) ∨ (r (hamA k + 10) = 6 ∧ 0x6A ≤ r (hamA k + 5) ∧ r (hamA k + 5) ≤ 255)
/-- inside a frame: low enough, unless the row knows the size because it has just been taken -/
def HamN (N : Nat) (r : Nat → Nat) (k : Nat) : Prop := Free r k ∧ (val N (hamA k + 10) < 256 → Low r k)
/-- between frames -/
def HamE (r : Nat → Nat) (k : Nat) : Prop := (r (hamA k + 1) = 0 ∨ r (hamA k + 1) = 1) ∧ Free r k ∧ Low r k
theorem ham_mem : ∀ k, k < 2 → ∀ i ∈ [0, 1, 3, 5, 9, 10], hamA k + i ∈ moveL ∧ (i ≠ 1 → hamA k + i ∈ hamL) := by decide +kernel
theorem hamL_mem : ∀ a ∈ hamL, a ∈ moveL := by decide +kernel
theorem home_lt : ∀ k, k < 2 → ∀ i, i < 4 → home k i < 256 := by decide +kernel
theorem HamE.of {r r' k} (hk : k < 2) (h : ∀ a ∈ moveL, r' a = r a) (hr : HamE r k) : HamE r' k := by
  have m := fun i hi => h _ (ham_mem k hk i hi).1
  have m0 : r' (hamA k) = r (hamA k) := m 0 (by decide)
  unfold HamE Free Low at hr ⊢
  rw [m0, m 1 (by decide), m 3 (by decide), m 5 (by decide), m 9 (by decide), m 10 (by decide)]; exact hr
theorem HamN.of {N r r' k} (hk : k < 2) (h : ∀ a ∈ moveL, r' a = r a) (hr : HamN N r k) : HamN N r' k := by
  have m := fun i hi => h _ (ham_mem k hk i hi).1
  have m0 : r' (hamA k) = r (hamA k) := m 0 (by decide)
  unfold HamN Free Low at hr ⊢
  rw [m0, m 1 (by decide), m 3 (by decide), m 5 (by decide), m 9 (by decide), m 10 (by decide)]; exact hr
theorem HamN.grow {N N' r k} (hk : k < 2) (h : HamN N r k) (hg : Grow N N') : HamN N' r k :=
  ⟨h.1, fun h1 => h.2 (Nat.lt_of_not_le fun h2 => by have := hg _ (mv_cell (ham_mem k hk 10 (by decide)).1) h2; omega)⟩
theorem splitHam_ok {r k} (hk : k < 2) (hr : Free r k) : Cov (splitHam k) r := by
  intro N hN
  have m := fun i hi => (ham_mem k hk i hi).1
  have m0 : hamA k ∈ moveL := m 0 (by decide)
  unfold splitHam
  cases h : is N (hamA k + 1) 0
  · exact Cov.id hN
  · have hl := home_lt k hk
    rcases hr ((hN.v (m 1 (by decide))).is h) with h1 | ⟨h1, h2, h3, h4, h5⟩
    · exact ⟨_, List.mem_cons_self .., hN.put (mv_cell m0) (by decide) h1, Grow.put (fun _ _ h => h) (mv_cell m0) (by decide)⟩
    · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.2 rfl),
        (((((hN.put (mv_cell m0) (by decide) h1).put (mv_cell (m 3 (by decide))) (hl 0 (by decide)) h2).put (mv_cell (m 5 (by decide))) (hl 1 (by decide)) h3).put (mv_cell (m 9 (by decide))) (hl 2 (by decide)) h4).put (mv_cell (m 10 (by decide))) (hl 3 (by decide)) h5),
        (((((Grow.put (fun _ _ h => h) (mv_cell m0) (by decide)).put (mv_cell (m 3 (by decide))) (hl 0 (by decide))).put (mv_cell (m 5 (by decide))) (hl 1 (by decide))).put (mv_cell (m 9 (by decide))) (hl 2 (by decide))).put (mv_cell (m 10 (by decide))) (hl 3 (by decide)))⟩
/-- who holds a hammer -/
def Hold (r : Nat → Nat) : Prop := (r 0x6217 = 0 ∧ r 0x6218 = 0 ∧ r 0x6681 = 0 ∧ r 0x6691 = 0) ∨
  ((r 0x6217 ≠ 0 ∨ r 0x6218 ≠ 0) ∧ ((r 0x6681 = 1 ∧ r 0x6691 = 0) ∨ (r 0x6681 = 0 ∧ r 0x6691 = 1)))
theorem Hold.of {r r'} (h : ∀ a ∈ moveL, r' a = r a) (hr : Hold r) : Hold r' := by
  unfold Hold at hr ⊢
  rw [h 0x6217 (by decide), h 0x6218 (by decide), h 0x6681 (by decide), h 0x6691 (by decide)]; exact hr
theorem hands_ok {N r a b} (hN : Knows N r) (h1 : r 0x6681 = a) (h2 : r 0x6691 = b) (ha : a < 256) (hb : b < 256) : Knows (hands N a b) r ∧ Grow N (hands N a b) :=
  ⟨(hN.put (by decide) ha h1).put (by decide) hb h2, (Grow.put (fun _ _ h => h) (by decide) ha).put (by decide) hb⟩
theorem splitW_ok {r} (hr : Hold r) : Cov splitW r := by
  intro N hN
  have v7 := hN.v (a := 0x6217) (by decide)
  have v8 := hN.v (a := 0x6218) (by decide)
  unfold splitW
  cases h : noHammer N
  · cases h' : is N 0x6217 1 || is N 0x6218 1
    · rcases hr with ⟨_, _, h1, h2⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨_, List.mem_cons_self .., hands_ok hN h1 h2 (by decide) (by decide)⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hands_ok hN h1 h2 (by decide) (by decide)⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)), hands_ok hN h1 h2 (by decide) (by decide)⟩
    · have h3 : r 0x6217 = 1 ∨ r 0x6218 = 1 := (Bool.or_eq_true_iff.1 h').imp v7.is v8.is
      rcases hr with ⟨h1, h2, _⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · omega
      · exact ⟨_, List.mem_cons_self .., hands_ok hN h1 h2 (by decide) (by decide)⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.2 rfl), hands_ok hN h1 h2 (by decide) (by decide)⟩
  · have h3 := Bool.and_eq_true_iff.1 h
    have h4 := v7.is h3.1; have h5 := v8.is h3.2
    rcases hr with ⟨_, _, h1, h2⟩ | ⟨h1, _⟩
    · exact ⟨_, List.mem_singleton.2 rfl, hands_ok hN h1 h2 (by decide) (by decide)⟩
    · omega
theorem holds_ok {N r} (hv : ∀ a ∈ moveL, Val N r a) (h : holds N = true) : Hold r := by
  have v7 := hv 0x6217 (by decide); have v8 := hv 0x6218 (by decide); have v1 := hv 0x6681 (by decide); have v2 := hv 0x6691 (by decide)
  unfold holds at h
  cases h' : noHammer N
  · rw [h'] at h
    simp only [cond, Bool.and_eq_true, Bool.or_eq_true] at h
    refine .inr ⟨?_, h.2.imp (fun h => ⟨v1.is h.1, v2.is h.2⟩) (fun h => ⟨v1.is h.1, v2.is h.2⟩)⟩
    rcases h.1 with h | h
    · have := v7.is h; exact .inl (by omega)
    · have := v8.is h; exact .inr (by omega)
  · rw [h'] at h
    have h3 := Bool.and_eq_true_iff.1 h'
    have h4 := Bool.and_eq_true_iff.1 h
    exact .inl ⟨v7.is h3.1, v8.is h3.2, v1.is h4.1, v2.is h4.2⟩

theorem splitJ_ok {r} (hr : Riv r) (hf : ∀ k, k < 2 → Free r k) : Cov splitJ r := by
  intro N hN
  unfold splitJ
  cases is N 0x6216 1
  · simp only [cond]; exact Cov.id hN
  · simp only [cond]
    refine splitAll_ok (fun g hg => ?_) N hN
    rcases List.mem_append.1 hg with h | h
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h; exact splitRiv_ok hr (nearRiv_lt hj)
    · cases h' : is N 0x6214 0x12
      · rw [h'] at h; cases h
      · rw [h'] at h
        simp only [cond, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact splitHam_ok (by decide) (hf 0 (by decide))
        · exact splitHam_ok (by decide) (hf 1 (by decide))
theorem splitR_ok {r} (hr : Riv r) (h0 : rS r ≠ 0) : Cov splitR r := by
  intro N hN
  have hb := hr.bounds
  unfold splitR
  refine splitAll_ok (fun g hg => ?_) N hN
  rcases List.mem_append.1 hg with h | h
  · cases h' : crossing N
    · rw [h'] at h; cases h
    · rw [h'] at h
      simp only [cond, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact splitRiv_ok hr (rivAt_lt N)
      · exact splitCnt_ok (hb.2.2 h0) hb.1
  · cases h' : is N 0x6216 0 && is N 0x6215 0
    · rw [h'] at h; cases h
    · rw [h'] at h
      simp only [cond] at h
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h; exact splitRiv_ok hr (nearRiv_lt hj)

/-! ### Time -/
def Time (HH S f w k : Nat) : Prop := ∃ j, j < 9 ∧ fld HH (9 * S + j) + fld w j + k ≤ f
theorem range9 {p : Nat → Bool} (h : ((List.range 9).all p) = true) {i} (hi : i < 9) : p i = true := List.all_eq_true.1 h i (List.mem_range.2 hi)
theorem Time.wle {HH S f w w' k} (h : Time HH S f w k) (hw : wle w' w k = true) : Time HH S f w' 0 := by
  obtain ⟨j, hj, h⟩ := h
  have := Nat.le_of_ble_eq_true (range9 hw hj)
  exact ⟨j, hj, by omega⟩
theorem onlyW_self : ∀ j, j < 9 → fld (onlyW j) j = 0 := by decide +kernel

/-- What is checked about the numbers: `DD` distances from nine sources to a rivet, `HH` least time for a set of rivets left and the last one taken. -/
structure Dist (DD HH : Nat) : Prop where
  step : allT (fun S => (List.range 8).all fun e => !Nat.beq (S / 2 ^ e % 2) 1 || (List.range 9).all fun j =>
    Nat.ble (fld HH (9 * (S - 2 ^ e) + e)) (fld HH (9 * S + j) + fld DD (9 * e + j))) 8 0 = true
  all : ((List.range 9).all fun j => Nat.ble (lastFrame + 1) (fld HH j)) = true
theorem Dist.pos {DD HH} (h : Dist DD HH) {S f w k} (ht : Time HH S f w k) (hf : f ≤ lastFrame) : S ≠ 0 := by
  rintro rfl
  obtain ⟨j, hj, h1⟩ := ht
  have h2 := Nat.le_of_ble_eq_true (range9 h.all hj)
  rw [Nat.mul_zero, Nat.zero_add] at h1; omega
theorem Dist.event {DD HH} (h : Dist DD HH) {S f w k e} (ht : Time HH S f w k) (hS : S < 256) (he : e < 8) (hb : S / 2 ^ e % 2 = 1) (hev : evTime DD e w k = true) :
    Time HH (S - 2 ^ e) f (onlyW e) 0 := by
  obtain ⟨j, hj, h1⟩ := ht
  have h2 := List.all_eq_true.1 (allT_ok h.step (Nat.zero_le S) hS) e (List.mem_range.2 he)
  rw [hb] at h2
  have h3 := Nat.le_of_ble_eq_true (range9 (p := fun j => Nat.ble (fld HH (9 * (S - 2 ^ e) + e)) (fld HH (9 * S + j) + fld DD (9 * e + j))) h2 hj)
  have h4 := Nat.le_of_ble_eq_true (range9 hev hj)
  exact ⟨e, by omega, by rw [onlyW_self e (by omega)]; omega⟩

/-! ### The property -/
section
variable (DD HH : Nat) (GG GL FF : Tab)
/-- the row is followed further: at the start of a listed flight, in a flight that ends in time, or on the ground in a table -/
def Step (f N w k : Nat) : Prop := (is N 0x6216 1 = true ∧ 
  ∃ n, f + 1 + n ≤ lastFrame ∧ (inFly FF n N w k = true ∨ fly DD GG GL FF n (N &&& airM) w k = true)) ∨ qGround GG GL N w k = true
def GoodQ (f : Nat) (q : Nat → Nat → Nat → Bool) : Prop := ∀ N w k, q N w k = true → Step DD GG GL FF f N w k
/-- inside a frame -/
structure In (f : Nat) (r : Ram) (q : Nat → Nat → Nat → Bool) (N w k : Nat) : Prop where
  good : GoodQ DD GG GL FF f q
  late : f < lastFrame
  riv : Riv r
  left : rS r ≠ 0
  ham : ∀ i, i < 2 → HamN N r i
  knows : Knows N r
  time : Time HH (rS r) f w k
def M0 (f : Nat) (r : Ram) : Prop := ∃ q N w k, In DD HH GG GL FF f r q N w k ∧ Hold r ∧ frame DD q N w k = true
def M1 (f : Nat) (r : Ram) : Prop := ∃ q N w k, In DD HH GG GL FF f r q N w k ∧ runJ1 (runR DD q w k) N = true
def M5 (f : Nat) (r : Ram) : Prop := ∃ q N w k, In DD HH GG GL FF f r q N w k ∧ runR DD q w k N = true
/-- after the rivets and the edges -/
structure M6 (f : Nat) (r : Ram) : Prop where
  late : f < lastFrame
  riv : Riv r
  left : rS r ≠ 0
  ham : ∀ i, i < 2 → HamE r i
  next : r 0x6200 = 0 ∨ Touch r ∨ (Hold r ∧ ∃ N w k, Knows N r ∧ Time HH (rS r) (f + 1) w k ∧ Step DD GG GL FF f N w k)
def M : Nat → Nat → Ram → Prop
  | 1 => M1 DD HH GG GL FF
  | 5 => M5 DD HH GG GL FF
  | 6 => M6 DD HH GG GL FF
  | _ => M0 DD HH GG GL FF
/-- what is checked by running the calculation on every row -/
structure Tables : Prop where
  dist : Dist DD HH
  ground : GG.all (rowG DD GG GL FF groundL) = true
  ladder : GL.all (rowG DD GG GL FF ladderL) = true
  flight : FF.all (rowF DD GG GL FF) = true
end

section
variable {DD HH : Nat} {GG GL FF : Tab}
theorem In.of {f r r' q N w k} (h : ∀ a ∈ moveL, r' a = r a) (hi : In DD HH GG GL FF f r q N w k) : In DD HH GG GL FF f r' q N w k := by
  obtain ⟨h1, h2⟩ := hi.riv.of (r' := r') fun a ha => h a (riv_mem a ha)
  exact ⟨hi.good, hi.late, h1, by rw [h2]; exact hi.left, fun i hk => (hi.ham i hk).of hk h, fun a ha hk => by rw [h a ha]; exact hi.knows a ha hk, by rw [h2]; exact hi.time⟩
theorem M6.of {f r r'} (h : ∀ a ∈ moveL, a ≠ 0x6200 → r' a = r a) (h0 : r' 0x6200 = r 0x6200 ∨ r' 0x6200 = 0) (hi : M6 DD HH GG GL FF f r) : M6 DD HH GG GL FF f r' := by
  have h6 : ∀ a ∈ rivL, a ≠ 0x6200 := by decide +kernel
  obtain ⟨h1, h2⟩ := hi.riv.of (r' := r') fun a ha => h a (riv_mem a ha) (h6 a ha)
  refine ⟨hi.late, h1, by rw [h2]; exact hi.left, fun k hk => ?_, ?_⟩
  · have h7 : ∀ k, k < 2 → ∀ i ∈ [0, 1, 3, 5, 9, 10], hamA k + i ≠ 0x6200 := by decide +kernel
    have m := fun i hi => h _ (ham_mem k hk i hi).1 (h7 k hk i hi)
    have m0 : r' (hamA k) = r (hamA k) := m 0 (by decide)
    have := hi.ham k hk
    unfold HamE Free Low at this ⊢
    rw [m0, m 1 (by decide), m 3 (by decide), m 5 (by decide), m 9 (by decide), m 10 (by decide)]; exact this
  · rcases h0 with h0 | h0
    · have h : ∀ a ∈ moveL, r' a = r a := fun a ha => by
        by_cases e : a = 0x6200
        · rw [e, h0]
        · exact h a ha e
      rcases hi.next with h3 | h3 | ⟨h3, N, w, k, h4, h5, h7⟩
      · exact .inl (h0.trans h3)
      · refine .inr (.inl ?_)
        obtain ⟨c, hc, h4⟩ := h3
        have hm : ∀ c ∈ squareCases, ∀ q ∈ c, q.1 ∈ moveL := by decide +kernel
        exact ⟨c, hc, fun q hq => by rw [h _ (hm c hc q hq)]; exact h4 q hq⟩
      · exact .inr (.inr ⟨h3.of h, N, w, k, fun a ha hk => by rw [h a ha]; exact h4 a ha hk, by rw [h2]; exact h5, h7⟩)
    · exact .inl h0

/-! ### Rows of the tables -/
theorem Tab.find_ok {p : Nat → Nat → Bool} {x w} : ∀ {t : Tab}, t.all p = true → t.find x = some w → p x w = true
  | .nil, _, h => by cases h
  | .node l c v r, ha, h => by
    simp only [Tab.all, Bool.and_eq_true] at ha
    unfold Tab.find at h
    cases h1 : Nat.blt x c
    · rw [h1] at h
      cases h2 : Nat.beq x c
      · rw [h2] at h; exact Tab.find_ok ha.2.2 h
      · rw [h2] at h; cases h; rw [Nat.eq_of_beq_eq_true h2]; exact ha.1
    · rw [h1] at h; exact Tab.find_ok ha.2.1 h
def DecOk (r : Nat → Nat) : List Nat → Nat → Prop
  | [], _ => True
  | a :: l, c => a ∈ cellL ∧ (256 ≤ c % 65536 → r a + 256 = c % 65536) ∧ DecOk r l (c / 65536)
theorem dec_ok {r} : ∀ {l : List Nat} {c N}, DecOk r l c → Knows N r → Knows (dec l c N) r
  | [], _, _, _, h => h
  | a :: l, c, N, ⟨h1, h2, h3⟩, h => by
    show Knows (dec l (c / 65536) (setF N (slot a) (c % 65536))) r
    refine dec_ok h3 fun b hb hk => ?_
    unfold val at hk ⊢
    rw [fld_set (Nat.mod_lt _ (by decide))] at hk ⊢
    split
    · rename_i e
      rw [if_pos e] at hk
      rw [slot_inj e (slot_of (mv_cell hb))]; exact h2 hk
    · rename_i e; rw [if_neg e] at hk; exact h b hb hk
theorem enc_dec {N r} (h : Knows N r) : ∀ (l m : List Nat) (c : Nat), (∀ a ∈ l, a ∈ moveL) → DecOk r m c →
    DecOk r (l.reverse ++ m) (l.foldl (fun c a => c * 65536 + val N a) c)
  | [], _, _, _, h => h
  | a :: l, m, c, hl, hm => by
    have ha := hl a (List.mem_cons_self ..)
    have hv : val N a < 65536 := fld_lt _ _
    rw [List.reverse_cons, List.append_assoc]
    refine enc_dec h l (a :: m) _ (fun b hb => hl b (List.mem_cons_of_mem _ hb)) ⟨mv_cell ha, ?_, ?_⟩
    · rw [show (c * 65536 + val N a) % 65536 = val N a by omega]; exact h a ha
    · rw [show (c * 65536 + val N a) / 65536 = c by omega]; exact hm
theorem knows_zero (r) : Knows 0 r := by intro a _ hk; unfold val at hk; rw [fld_nil] at hk; omega
theorem row_knows {N r l} (h : Knows N r) (hl : ∀ a ∈ l, a ∈ moveL) : Knows (dec l.reverse (enc l N) 0) r := by
  refine dec_ok ?_ (knows_zero r)
  have := enc_dec h l [] 0 hl trivial
  rw [List.append_nil] at this; exact this
theorem inTab_ok {p : Nat → Nat → Bool} {t : Tab} (ht : t.all p = true) {l N w k} (h : inTab t l N w k = true) : ∃ w', p (enc l N) w' = true ∧ wle w' w k = true := by
  unfold inTab at h
  split at h
  · rename_i w' hw; exact ⟨w', Tab.find_ok ht hw, h⟩
  · cases h
theorem air_knows {N r} (h : Knows N r) : Knows (N &&& airM) r := by
  have key : (moveL.all fun a => Nat.beq (val airM a) 0 || Nat.beq (val airM a) 65535) = true := by decide +kernel
  intro a ha hk
  have h1 : val (N &&& airM) a = val N a &&& val airM a := fld_and
  have h2 := List.all_eq_true.1 key a ha
  simp only [Bool.or_eq_true] at h2
  rcases h2 with h2 | h2
  · rw [h1, Nat.eq_of_beq_eq_true h2, Nat.and_zero] at hk; omega
  · have h3 : val N a < 2 ^ 16 := fld_lt _ _
    rw [h1, Nat.eq_of_beq_eq_true h2, show (65535 : Nat) = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h3] at hk ⊢
    exact h a ha hk

theorem inFly_ok {p : Nat → Nat → Bool} {t : Tab} (ht : t.all p = true) {n N w k} (h : inFly t n N w k = true) :
    ∃ w', p (enc firstL N) w' = true ∧ fld w' 9 ≤ n ∧ wle w' w k = true := by
  unfold inFly at h
  split at h
  · rename_i w' hw
    simp only [Bool.and_eq_true] at h
    exact ⟨w', Tab.find_ok ht hw, Nat.le_of_ble_eq_true h.1, h.2⟩
  · cases h
theorem fly_step {n N w k} (h : fly DD GG GL FF n N w k = true) : ∃ m, n = m + 1 ∧
    frame DD (fun N w k => bif is N 0x6216 1 then (inFly FF m N w k || force (N &&& airM) fun N => fly DD GG GL FF m N w k) else qGround GG GL N w k) N w k = true := by
  cases n with
  | zero => cases h
  | succ m => exact ⟨m, rfl, h⟩
theorem good_fly {f m} (hf : f + 1 + m ≤ lastFrame) :
    GoodQ DD GG GL FF f (fun N w k => bif is N 0x6216 1 then (inFly FF m N w k || force (N &&& airM) fun N => fly DD GG GL FF m N w k) else qGround GG GL N w k) := by
  intro N w k h
  cases h1 : is N 0x6216 1
  · simp only [h1, cond] at h; exact .inr h
  · simp only [h1, cond, force_eq, Bool.or_eq_true] at h; exact .inl ⟨h1, m, hf, h⟩
theorem good_step {f} (hf : f ≤ timeUp) : GoodQ DD GG GL FF f (qStep GG GL FF) := by
  intro N w k h
  unfold qStep at h
  cases h1 : is N 0x6216 1
  · rw [h1] at h; exact .inr h
  · rw [h1] at h
    have e1 : timeUp = 1105 := rfl
    have e2 : lastFrame = 1230 := rfl
    exact .inl ⟨h1, 120, by omega, .inl h⟩
theorem firstL_mem : ∀ a ∈ firstL, a ∈ moveL := by decide +kernel
theorem groundL_mem : ∀ a ∈ groundL, a ∈ moveL := by decide +kernel
theorem ladderL_mem : ∀ a ∈ ladderL, a ∈ moveL := by decide +kernel

/-- THE STEP from one play frame to the next -/
theorem tick (ht : Tables DD HH GG GL FF) {f r} (h : M6 DD HH GG GL FF f r) (h0 : r 0x6200 ≠ 0) (h1 : ¬ Touch r) (h2 : f < timeUp ∨ r 0x6216 ≠ 0) : M0 DD HH GG GL FF (f + 1) r := by
  rcases h.next with h3 | h3 | ⟨hh, N, w, k, hN, hT, hs⟩
  · exact absurd h3 h0
  · exact absurd h3 h1
  have mk : ∀ {q N w k}, GoodQ DD GG GL FF (f + 1) q → f + 1 < lastFrame → Knows N r → Time HH (rS r) (f + 1) w k → frame DD q N w k = true → M0 DD HH GG GL FF (f + 1) r :=
    fun h1 h2 h3 h4 h5 => ⟨_, _, _, _, ⟨h1, h2, h.riv, h.left, fun i hi => ⟨(h.ham i hi).2.1, fun _ => (h.ham i hi).2.2⟩, h3, h4⟩, hh, h5⟩
  have e1 : timeUp = 1105 := rfl
  have e2 : lastFrame = 1230 := rfl
  rcases hs with ⟨_, n, hf, hs | hs⟩ | hs
  · obtain ⟨w', h3, h6, h4⟩ := inFly_ok ht.flight hs
    unfold rowF at h3; rw [force_eq] at h3
    obtain ⟨m, hm, h5⟩ := fly_step h3
    exact mk (good_fly (by omega)) (by omega) (row_knows hN firstL_mem) (hT.wle h4) h5
  · obtain ⟨m, hm, h5⟩ := fly_step hs
    exact mk (good_fly (by omega)) (by omega) (air_knows hN) hT h5
  · unfold qGround at hs
    simp only [Bool.and_eq_true] at hs
    have h6 := (hN.v (a := 0x6216) (by decide)).is hs.1
    have hf : f < timeUp := h2.resolve_right fun h => h h6
    have h7 := hs.2
    cases h8 : is N 0x6215 0
    · rw [h8] at h7
      obtain ⟨w', h3, h4⟩ := inTab_ok ht.ladder h7
      unfold rowG at h3; rw [force_eq] at h3
      exact mk (good_step (by omega)) (by omega) (row_knows hN ladderL_mem) (hT.wle h4) h3
    · rw [h8] at h7
      obtain ⟨w', h3, h4⟩ := inTab_ok ht.ground h7
      unfold rowG at h3; rw [force_eq] at h3
      exact mk (good_step (by omega)) (by omega) (row_knows hN groundL_mem) (hT.wle h4) h3
end
end DK.Row
