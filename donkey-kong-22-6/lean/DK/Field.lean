import DK.Row
/-! # Rows as statements about the memory: the arithmetic of the packed numbers -/
namespace DK.Row

theorem fld_eq (N i : Nat) : fld N i = N / 2 ^ (16 * i) % 65536 := by unfold fld; rw [Nat.shiftRight_eq_div_pow]
theorem fld_lt (N i : Nat) : fld N i < 65536 := by rw [fld_eq]; exact Nat.mod_lt _ (by decide)
theorem pow_split {i j : Nat} (h : i < j) : 2 ^ (16 * j) = 2 ^ (16 * i) * (65536 * 2 ^ (16 * (j - i - 1))) := by
  rw [show (65536 : Nat) = 2 ^ 16 from rfl, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega

/-- adding `w` at place `i`, where it fits -/
theorem fld_add {N i j w : Nat} (h : fld N i + w < 65536) : fld (N + w <<< (16 * i)) j = if j = i then fld N i + w else fld N j := by
  simp only [fld_eq, Nat.shiftLeft_eq] at h ⊢
  have hp : ∀ k, 0 < 2 ^ k := fun k => Nat.pow_pos (by decide)
  split
  · rename_i hj; subst hj
    rw [Nat.add_mul_div_right _ _ (hp _)]; omega
  · rename_i hj
    rcases Nat.lt_or_gt_of_ne hj with hj | hj
    · have e := pow_split hj
      rw [e, show w * (2 ^ (16 * j) * (65536 * 2 ^ (16 * (i - j - 1)))) = (65536 * (w * 2 ^ (16 * (i - j - 1)))) * 2 ^ (16 * j) by ac_rfl,
        Nat.add_mul_div_right _ _ (hp _), Nat.add_mul_mod_self_left]
    · have e := pow_split hj
      rw [e, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul N, Nat.add_mul_div_right _ _ (hp _), ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      congr 2
      generalize N / 2 ^ (16 * i) = x at h ⊢
      omega
theorem fld_zero {N i j : Nat} : fld (N - (fld N i) <<< (16 * i)) j = if j = i then 0 else fld N j := by
  have hle : (fld N i) <<< (16 * i) ≤ N := by
    rw [fld_eq, Nat.shiftLeft_eq]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mod_le _ _)) (Nat.div_mul_le_self _ _)
  have h0 : fld (N - (fld N i) <<< (16 * i)) i = 0 := by
    rw [fld_eq (N - _), Nat.shiftLeft_eq, fld_eq]
    have hp : 0 < 2 ^ (16 * i) := Nat.pow_pos (by decide)
    have h1 := Nat.div_add_mod N (2 ^ (16 * i))
    have h2 := Nat.div_add_mod (N / 2 ^ (16 * i)) 65536
    generalize N / 2 ^ (16 * i) = x at h1 h2 ⊢
    have h3 : N - x % 65536 * 2 ^ (16 * i) = N % 2 ^ (16 * i) + (65536 * (x / 65536)) * 2 ^ (16 * i) := by
      have : 2 ^ (16 * i) * x = (65536 * (x / 65536)) * 2 ^ (16 * i) + x % 65536 * 2 ^ (16 * i) := by rw [← Nat.add_mul, h2, Nat.mul_comm]
      omega
    rw [h3, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt (Nat.mod_lt _ hp), Nat.zero_add, Nat.mul_mod_right]
  split
  · rename_i hj; rw [hj]; exact h0
  · rename_i hj
    have h1 := fld_add (N := N - (fld N i) <<< (16 * i)) (i := i) (j := j) (w := fld N i) (by rw [h0, Nat.zero_add]; exact fld_lt _ _)
    rw [if_neg hj, Nat.sub_add_cancel hle] at h1
    exact h1.symm
theorem fld_set {N i j w : Nat} (hw : w < 65536) : fld (setF N i w) j = if j = i then w else fld N j := by
  unfold setF
  have h0 : fld (N - (fld N i) <<< (16 * i)) i = 0 := by rw [fld_zero, if_pos rfl]
  rw [fld_add (by rw [h0]; omega), h0, Nat.zero_add]
  split
  · rfl
  · rename_i h; rw [fld_zero, if_neg h]
theorem fld_and {N M i : Nat} : fld (N &&& M) i = fld N i &&& fld M i := by
  rw [fld_eq, fld_eq, fld_eq, Nat.and_div_two_pow, show 65536 = 2 ^ 16 from rfl, Nat.and_mod_two_pow]

/-! ### Places -/
/-- the address back from the place -/
def cellOf (i : Nat) : Nat :=
  bif Nat.blt i 0xC0 then i + 0x6200 else bif Nat.blt i 0x103 then i + 0x6285 else bif Nat.blt i 0x130 then i + 0x6570 else bif Nat.blt i 0x142 then i + 0x73FA else i + 0x7588
theorem cond_blt {α : Type} {a b : Nat} {x y : α} : (bif Nat.blt a b then x else y) = if a < b then x else y := by
  by_cases h : a < b
  · rw [blt_iff.2 h, if_pos h]; rfl
  · rw [blt_f (Nat.le_of_not_lt h), if_neg h]; rfl
theorem cellOf_slot0 {a : Nat} (hn : slot0 a ≠ 511) : cellOf (slot0 a) = a := by
  unfold slot0 at hn ⊢
  unfold cellOf
  simp only [cond_blt] at hn ⊢
  split at hn
  · exact absurd rfl hn
  rename_i h1; rw [if_neg h1]
  split at hn
  · rename_i h2; rw [if_pos h2, if_pos (by omega)]; omega
  rename_i h2; rw [if_neg h2]
  split at hn
  · exact absurd rfl hn
  rename_i h3; rw [if_neg h3]
  split at hn
  · rename_i h4; rw [if_pos h4, if_neg (by omega), if_pos (by omega)]; omega
  rename_i h4; rw [if_neg h4]
  split at hn
  · exact absurd rfl hn
  rename_i h5; rw [if_neg h5]
  split at hn
  · rename_i h6; rw [if_pos h6, if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
  rename_i h6; rw [if_neg h6]
  split at hn
  · exact absurd rfl hn
  rename_i h7; rw [if_neg h7]
  split at hn
  · rename_i h8; rw [if_pos h8, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
  rename_i h8; rw [if_neg h8]
  split at hn
  · exact absurd rfl hn
  rename_i h9; rw [if_neg h9]
  split at hn
  · rename_i h10; rw [if_pos h10, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
  · exact absurd rfl hn
theorem slot0_inj {a b : Nat} (h : slot0 a = slot0 b) (hn : slot0 a ≠ 511) : a = b := by
  rw [← cellOf_slot0 hn, h, cellOf_slot0 (h ▸ hn)]
theorem slot_cases (a : Nat) : slot a = 511 ∨ (slot a = slot0 a ∧ (used >>> slot0 a) % 2 = 1) := by
  show (bif Nat.beq (used >>> slot0 a % 2) 1 then slot0 a else 511) = 511 ∨ ((bif Nat.beq (used >>> slot0 a % 2) 1 then slot0 a else 511) = slot0 a ∧ _)
  cases h : Nat.beq (used >>> slot0 a % 2) 1
  · exact .inl rfl
  · exact .inr ⟨rfl, Nat.eq_of_beq_eq_true h⟩
theorem slot_inj {a b : Nat} (h : slot a = slot b) (hn : slot a ≠ 511) : a = b := by
  rcases slot_cases a with h1 | h1
  · exact absurd h1 hn
  rcases slot_cases b with h2 | h2
  · rw [h, h2] at hn; exact absurd rfl hn
  exact slot0_inj (by rw [← h1.1, h, h2.1]) (by rw [← h1.1]; exact hn)
/-- the followed cells are the ones in the list -/
theorem slot_mem {a : Nat} (h : slot a ≠ 511) : a ∈ cellL := by
  have ha : slot0 a ≠ 511 := by
    rcases slot_cases a with h1 | h1
    · exact absurd h1 h
    · rw [← h1.1]; exact h
  have hb : 0x6200 ≤ a ∧ a < 0x7800 := by
    refine ⟨Nat.le_of_not_lt fun h1 => ha ?_, Nat.lt_of_not_le fun h1 => ha ?_⟩
    · unfold slot0; rw [cond_blt, if_pos h1]
    · unfold slot0; simp only [cond_blt]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have key : allT (fun a => Nat.beq (slot a) 511 || cellL.contains a) 13 0x6000 = true := by decide +kernel
  have := allT_ok (i := a) key (by omega) (by omega)
  simp only [Bool.or_eq_true] at this
  rcases this with h1 | h1
  · exact absurd (Nat.eq_of_beq_eq_true h1) h
  · simpa using h1
theorem slot_of {a : Nat} (h : a ∈ cellL) : slot a ≠ 511 := by
  have key : (cellL.all fun a => !Nat.beq (slot a) 511) = true := by decide +kernel
  have := List.all_eq_true.1 key a h
  intro h1; rw [h1] at this; exact absurd this (by decide)

/-- a row says the truth about the memory `r` -/
def Knows (N : Nat) (r : Ram) : Prop := ∀ a ∈ moveL, 256 ≤ val N a → r a + 256 = val N a
theorem val_put {N a b v : Nat} (ha : a ∈ cellL) (hb : b ∈ cellL) (hv : v < 256) : val (put N a v) b = if b = a then 256 + v else val N b := by
  unfold val put
  rw [fld_set (by omega)]
  by_cases h : b = a
  · rw [if_pos h, if_pos (by rw [h])]
  · rw [if_neg h, if_neg fun h1 => h (slot_inj h1 (slot_of hb))]
theorem Knows.put {N a v : Nat} {r : Ram} (h : Knows N r) (ha : a ∈ cellL) (hv : v < 256) (hr : r a = v) : Knows (put N a v) r := by
  intro b hb hk
  have hb' : b ∈ cellL := List.mem_append_left _ hb
  rw [val_put ha hb' hv] at hk ⊢
  split
  · rename_i h; rw [h, hr]; omega
  · rename_i h'; rw [if_neg h'] at hk; exact h b hb hk
end DK.Row
