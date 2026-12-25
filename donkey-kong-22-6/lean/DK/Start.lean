import DK.MoveProof
import DK.TabRead
/-! # The start of the screen has the property `M` -/
namespace DK.Row
/-- Jumpman, the rivets and the hammers are as they are at every start of the screen -/
def StartMove (r : Ram) : Prop := ∀ p ∈ startCells, r p.1 = p.2
theorem start_knows {r : Ram} (h : StartMove r) : Knows startN r := by
  have key : ∀ (l : List (Nat × Nat)) (n : Nat), (∀ p ∈ l, p.1 ∈ cellL ∧ p.2 < 256 ∧ r p.1 = p.2) → Knows n r →
      Knows (l.foldl (fun n p => bif groundL.contains p.1 then put n p.1 p.2 else n) n) r := by
    intro l
    induction l with
    | nil => intro n _ h; exact h
    | cons p l ih =>
      intro n hl hn
      obtain ⟨h1, h2, h3⟩ := hl p (List.mem_cons_self ..)
      refine ih _ (fun q hq => hl q (List.mem_cons_of_mem _ hq)) ?_
      show Knows (bif groundL.contains p.1 then put n p.1 p.2 else n) r
      cases groundL.contains p.1
      · exact hn
      · exact hn.put h1 h2 h3
  have c : (startCells.all fun p => cellL.contains p.1 && Nat.blt p.2 256) = true := by decide +kernel
  refine key startCells 0 (fun p hp => ?_) (knows_zero r)
  have := List.all_eq_true.1 c p hp
  simp only [Bool.and_eq_true] at this
  exact ⟨by simpa using this.1, blt_iff.1 this.2, h p hp⟩
theorem start_riv {r : Ram} (h : StartMove r) : Riv r ∧ rS r = 255 := by
  have g : ∀ a v, startCells.contains (a, v) = true → r a = v := fun a v hm => h (a, v) (by simpa using hm)
  have f : ∀ j, j < 8 → r (0x6292 + j) = 1 := fun j hj => g _ _ ((by decide +kernel : ∀ j, j < 8 → startCells.contains (0x6292 + j, 1) = true) j hj)
  have t : ∀ j, j < 8 → ∀ k, k < 3 → r (tileA j + k) = tileV 1 k := fun j hj k hk =>
    g _ _ ((by decide +kernel : ∀ j, j < 8 → ∀ k, k < 3 → startCells.contains (tileA j + k, tileV 1 k) = true) j hj k hk)
  have f0 := f 0 (by decide); have f1 := f 1 (by decide); have f2 := f 2 (by decide); have f3 := f 3 (by decide)
  have f4 := f 4 (by decide); have f5 := f 5 (by decide); have f6 := f 6 (by decide); have f7 := f 7 (by decide)
  have c := g 0x6290 8 (by decide +kernel)
  simp only [Nat.reduceAdd] at f0 f1 f2 f3 f4 f5 f6 f7
  refine ⟨⟨fun j hj => by rw [f j hj]; decide, fun j hj k hk => by rw [f j hj]; exact t j hj k hk, ?_⟩, ?_⟩
  · omega
  · unfold rS; omega
theorem start_ham {r : Ram} (h : StartMove r) : ∀ k, k < 2 → r (hamA k + 1) = 0 ∧ r (hamA k) = 1 ∧ r (hamA k + 3) = home k 0 ∧ r (hamA k + 5) = home k 1 ∧ r (hamA k + 9) = home k 2 ∧ r (hamA k + 10) = home k 3 := by
  intro k hk
  have g : ∀ a v, startCells.contains (a, v) = true → r a = v := fun a v hm => h (a, v) (by simpa using hm)
  have c : ∀ k, k < 2 → (startCells.contains (hamA k + 1, 0) && (startCells.contains (hamA k, 1) && (startCells.contains (hamA k + 3, home k 0) && (startCells.contains (hamA k + 5, home k 1) &&
    (startCells.contains (hamA k + 9, home k 2) && startCells.contains (hamA k + 10, home k 3)))))) = true := by decide +kernel
  have := c k hk
  simp only [Bool.and_eq_true] at this
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := this
  exact ⟨g _ _ h1, g _ _ h2, g _ _ h3, g _ _ h4, g _ _ h5, g _ _ h6⟩
theorem start_M {DD HH : Nat} {GG GL FF : Tab} (ht : Tables DD HH GG GL FF) (hH : fld HH (9 * 255 + 8) = 0) (hs : inTab GG groundL startN (onlyW 8) 0 = true) {r : Ram} (h : StartMove r) :
    M DD HH GG GL FF 0 0 r := by
  obtain ⟨w', h3, h4⟩ := inTab_ok ht.ground hs
  unfold rowG at h3; rw [force_eq] at h3
  obtain ⟨g1, g2⟩ := start_riv h
  have gh := start_ham h
  have hT : Time HH (rS r) 0 (onlyW 8) 0 := ⟨8, by decide, by rw [g2, hH, onlyW_self 8 (by decide)]; exact Nat.le_refl 0⟩
  have g : ∀ a v, startCells.contains (a, v) = true → r a = v := fun a v hm => h (a, v) (by simpa using hm)
  refine ⟨qStep GG GL FF, _, _, _, ⟨good_step (Nat.zero_le _), by decide, g1, by rw [g2]; decide, fun k hk => ?_, row_knows (start_knows h) groundL_mem, hT.wle h4⟩, ?_, h3⟩
  · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := gh k hk
    exact ⟨fun _ => .inr ⟨e2, e3, e4, e5, e6⟩, fun _ h => by omega⟩
  · exact .inl ⟨g _ _ (by decide +kernel), g _ _ (by decide +kernel), g _ _ (by decide +kernel), g _ _ (by decide +kernel)⟩
end DK.Row
