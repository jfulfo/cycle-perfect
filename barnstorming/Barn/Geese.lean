import Barn.Well
/-!
# Geese

A goose hit sets the forward speed to 16.  Right after a backward knock that would be a gain, so the bound for the loops
needs to know that no goose is near then: during a knock every goose is moved 2 px per frame to the right.
-/
namespace Barn

/-- What the bounds assume about the tables and pictures of the geese. -/
structure GooseFacts (W : World) : Prop where
  contact : ∀ k y x c a pa, W.goose k y x c a pa = true → y ≤ 65 ∧ ((9 ≤ x ∧ x ≤ 35) ∨ (98 ≤ x ∧ c = true))
  limit : ∀ t, W.gooseLimit t ≤ 98
  next : ∀ c, 1 ≤ W.gooseNext c ∧ W.gooseNext c ≤ 160
  bit1 : W.gooseBit 1 = 4
  bit2 : W.gooseBit 2 = 2
  bit3 : W.gooseBit 3 = 1

/-- Number of the bit that says whether a lane is flying. -/
def flying (gf j : Nat) : Bool := gf / 2 ^ j % 2 == 1

theorem flying_testBit (gf j : Nat) : flying gf j = gf.testBit j := by
  unfold flying
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : gf / 2 ^ j % 2 = 1 <;> simp [h]

/-- One frame of one lane; `b` says whether it is flying, `y` is the height in the new picture. -/
def laneStep (W : World) (k : Nat) (dx : Nat) (b : Bool) (g : Lane) (an f2 y pa : Nat) : Lane :=
  drawLane W k y pa (gooseHit f2 { (if b then moveLane W dx g else (g, false)).1 with anim := an }).1

/-- True for all lanes at all times. -/
structure LaneOK (y : Nat) (b : Bool) (g : Lane) : Prop where
  x : g.x ≤ 162
  tmr : g.tmr ≤ 48
  off : b = false → g.x = 0
  copy : g.copy ≠ 0 → 1 ≤ g.x ∧ g.x ≤ 99
  hit0 : g.hit = true → g.tmr = 0 → y ≤ 66 ∧ ((9 ≤ g.x ∧ g.x ≤ 35) ∨ (98 ≤ g.x ∧ g.x ≤ 99))
  hit1 : g.hit = true → g.tmr ≠ 0 → 7 ≤ g.x ∧ g.x ≤ 101

/-- What one frame does to a lane. -/
inductive LaneMove (dx : Nat) (b : Bool) (g : Lane) (y : Nat) (still : Bool) (g' : Lane) : Prop
  | idle (hb : b = false) (h0 : g.x = 0) (x : g'.x = 0) (hit : g'.hit = false) (tmr : g'.tmr = g.tmr - 1)
      (copy : g'.copy ≠ 0 → g.copy ≠ 0) (st : still = false)
  | fly (n : Nat) (hb : b = true) (hn : (dx = 255 ∧ n = (if g.x = 0 then 160 else g.x) + 2) ∨
        (dx ≤ 3 ∧ n + dx = (if g.x = 0 then 160 else g.x) + 1))
      (n0 : 1 ≤ n) (n1 : n ≤ 160) (x0 : g.tmr = 0 → g'.x = n) (x1 : g.tmr ≠ 0 → g'.x = n + 2)
      (t0 : g.tmr = 0 → g.hit = true → g'.tmr = 48) (t1 : g.tmr = 0 → g.hit = false → g'.tmr = 0)
      (t2 : g.tmr ≠ 0 → g'.tmr = g.tmr - 1) (copy : g'.copy ≠ 0 → n ≤ 97)
      (hit : g'.hit = true → (g.tmr = 0 ∧ g.hit = true) ∨
        (y ≤ 65 ∧ ((9 ≤ g'.x ∧ g'.x ≤ 35) ∨ (98 ≤ g'.x ∧ g'.copy ≠ 0)))) (st : still = true)
  | gone (hb : b = true) (c0 : g.copy = 0) (x : g'.x = 0) (hit : g'.hit = false) (tmr : g'.tmr ≤ 48) (copy : g'.copy = 0)
      (st : still = false)
      (hn : (dx = 255 ∧ 159 ≤ (if g.x = 0 then 160 else g.x)) ∨ (dx ≤ 3 ∧ (160 ≤ g.x ∨ g.x ≤ 2)))
  | jump (hb : b = true) (c0 : g.copy ≠ 0) (x0 : 1 ≤ g.x) (x1 : g.x ≤ 2) (hdx : 2 ≤ dx ∧ dx ≤ 3) (x : 1 ≤ g'.x)
      (x2 : g'.x ≤ 162) (tmr : g'.tmr ≤ 48) (copy : g'.copy = 0)
      (hit : g'.hit = true → y ≤ 65 ∧ (9 ≤ g'.x ∧ g'.x ≤ 35)) (st : still = true)

theorem lane_move (W : World) (G : GooseFacts W) (k dx : Nat) (b : Bool) (g : Lane) (an f2 y0 y pa : Nat)
    (h : LaneOK y0 b g) (hdx : dx = 255 ∨ dx ≤ 3) :
    LaneMove dx b g y (b && !(moveLane W dx g).2) (laneStep W k dx b g an f2 y pa) := by
  obtain ⟨x, copy, num, typ, anim, hit, tmr⟩ := g
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only at h1 h2 h3 h4 h5 h6
  have hC : ∀ x c a, W.goose k y x c a pa = true → y ≤ 65 ∧ ((9 ≤ x ∧ x ≤ 35) ∨ (98 ≤ x ∧ c = true)) :=
    fun x c a => G.contact k y x c a pa
  cases b
  · have hx := h3 rfl
    subst hx
    have hh : hit = false := by
      cases hit
      · rfl
      · by_cases ht : tmr = 0
        · have := h5 rfl ht; omega
        · have := h6 rfl ht; omega
    subst hh
    have hc : ∀ c a, W.goose k y 0 c a pa = false := by
      intro c a
      cases e : W.goose k y 0 c a pa
      · rfl
      · have := hC _ _ _ e; omega
    refine .idle rfl rfl ?_ ?_ ?_ ?_ rfl <;> by_cases ht : tmr = 0 <;> simp [laneStep, gooseHit, drawLane, ht, hc]
  · have hn : ∃ n, (((if x = 0 then 160 else x) + 256 - (dx + 255) % 256) % 256) = n ∧
        ((dx = 255 ∧ n = (if x = 0 then 160 else x) + 2) ∨ (dx ≤ 3 ∧ n + dx = (if x = 0 then 160 else x) + 1) ∨
          (dx = 3 ∧ x = 1 ∧ n = 255)) := by
      refine ⟨_, rfl, ?_⟩
      generalize hp : (if x = 0 then 160 else x) = p
      have : 1 ≤ p ∧ p ≤ 162 ∧ (p = 1 → x = 1) := by split at hp <;> omega
      rcases hdx with hd | hd
      · subst hd; left; omega
      · right
        by_cases h0 : dx = 0
        · subst h0; left; omega
        · have : (dx + 255) % 256 = dx - 1 := by omega
          rw [this]; omega
    obtain ⟨n, hn1, hn2⟩ := hn
    have hL := G.limit typ
    have hN := G.next copy
    by_cases hr : n ≠ 0 ∧ n < 161
    · have hm : moveLane W dx ⟨x, copy, num, typ, anim, hit, tmr⟩ =
          (⟨n, if n < W.gooseLimit typ then typ else 0, num, typ, anim, hit, tmr⟩, false) := by
        unfold moveLane; dsimp only; rw [hn1, ite_eq_left hr]
      have hcp : (if n < W.gooseLimit typ then typ else 0) ≠ 0 → n ≤ 97 := by
        intro e; split at e <;> omega
      refine .fly n rfl (by dsimp only; omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by rw [hm]; rfl) <;>
        simp only [laneStep, ite_true, hm] <;> generalize (if n < W.gooseLimit typ then typ else 0) = cp at hcp ⊢
      · intro ht; subst ht; cases hit <;> simp [gooseHit, drawLane]
      · intro ht; simp [gooseHit, drawLane, ht, show n ≠ 0 from hr.1]
      · intro ht hh; subst ht hh; simp [gooseHit, drawLane]
      · intro ht hh; subst ht hh; simp [gooseHit, drawLane]
      · intro ht; simp [gooseHit, drawLane, ht, show n ≠ 0 from hr.1]
      · intro e; apply hcp; intro e2; apply e; subst e2
        by_cases ht : tmr = 0 <;> cases hit <;> simp [gooseHit, drawLane, ht, show n ≠ 0 from hr.1]
      · by_cases ht : tmr = 0
        · subst ht
          cases hit
          · simp only [gooseHit, drawLane]; simp
            intro e; have := hC _ _ _ e; simp at this; exact this
          · intro _; left; exact ⟨rfl, rfl⟩
        · simp only [gooseHit, drawLane, ne_eq, ht, not_false_eq_true, ite_true, hr.1]; simp
          intro e; have := hC _ _ _ e; simp at this; exact this
    · by_cases hc : copy = 0
      · subst hc
        have hm : moveLane W dx ⟨x, 0, num, typ, anim, hit, tmr⟩ =
            (⟨0, 0, (num + 1) % 4, W.gooseType ((num + 1) % 4), anim, hit, tmr⟩, true) := by
          unfold moveLane; dsimp only; rw [hn1, ite_eq_right hr]; simp
        have hh : hit = false := by
          cases hit
          · rfl
          · exfalso
            by_cases ht : tmr = 0
            · have := h5 rfl ht; rw [ite_eq_right (by omega)] at hn2; omega
            · have := h6 rfl ht; rw [ite_eq_right (by omega)] at hn2; omega
        subst hh
        have hg : ∀ c a, W.goose k y 0 c a pa = false := by
          intro c a
          cases e : W.goose k y 0 c a pa
          · rfl
          · have := hC _ _ _ e; omega
        refine .gone rfl rfl ?_ ?_ ?_ ?_ ?_ ?_
        · simp only [laneStep, ite_true, hm]; by_cases ht : tmr = 0 <;> simp [gooseHit, drawLane, ht]
        · simp only [laneStep, ite_true, hm]; by_cases ht : tmr = 0 <;> simp [gooseHit, drawLane, ht, hg]
        · simp only [laneStep, ite_true, hm]; by_cases ht : tmr = 0 <;> simp [gooseHit, drawLane, ht]; omega
        · simp only [laneStep, ite_true, hm]; by_cases ht : tmr = 0 <;> simp [gooseHit, drawLane, ht]
        · rw [hm]; rfl
        · show _ ∨ (_ ∧ (160 ≤ x ∨ x ≤ 2)); dsimp only; split at hn2 <;> omega
      · have hx := h4 hc
        have hm : moveLane W dx ⟨x, copy, num, typ, anim, hit, tmr⟩ =
            (⟨W.gooseNext copy, 0, num, 0, anim, hit, tmr⟩, false) := by
          unfold moveLane; dsimp only; rw [hn1, ite_eq_right hr, ite_eq_left hc]
        have hr' : n = 0 ∨ 161 ≤ n := by omega
        have hhx : 1 ≤ x ∧ x ≤ 2 ∧ 2 ≤ dx ∧ dx ≤ 3 := by split at hn2 <;> omega
        have hh : hit = false := by
          cases hit
          · rfl
          · exfalso
            by_cases ht : tmr = 0
            · have := h5 rfl ht; omega
            · have := h6 rfl ht; omega
        subst hh
        refine .jump rfl hc hhx.1 hhx.2.1 hhx.2.2 ?_ ?_ ?_ ?_ ?_ (by rw [hm]; rfl) <;> simp only [laneStep, ite_true, hm] <;>
          by_cases ht : tmr = 0 <;> simp [gooseHit, drawLane, ht, show W.gooseNext copy ≠ 0 by omega]
        · omega
        · omega
        · omega
        · omega
        · intro e; have := hC _ _ _ e; simp at this; exact this
        · intro e; have := hC _ _ _ e; simp at this; exact this

/-- `b'`: flying in the new state; a lane that has stopped only flies again after a launch. -/
theorem lane_ok {dx y0 y y' : Nat} {b b' still : Bool} {g g' : Lane} (h : LaneOK y0 b g)
    (M : LaneMove dx b g y still g') (hb' : still = true → b' = true) (hs : b = true → still = false → g'.x = 0)
    (hy : y' ≤ y + 1) : LaneOK y' b' g' := by
  have hh0 := h.hit0; have hh1 := h.hit1; have hcp := h.copy; have hx := h.x; have htm := h.tmr
  rcases M with ⟨hb, h0, x, hit, tmr, copy, st⟩ | ⟨n, hb, hn, n0, n1, x0, x1, t0, t1, t2, copy, hit, hst'⟩ |
    ⟨hb, c0, x, hit, tmr, copy, st, hn⟩ | ⟨hb, c0, x0, x1, hdx, x, x2, tmr, copy, hit, hst'⟩
  · exact ⟨by omega, by omega, fun _ => x, fun e => by have := @copy; have := @hcp; simp_all, fun e => by simp [hit] at e, fun e => by simp [hit] at e⟩
  · have hst : b' = false → g'.x = 0 := by
      intro e; cases hs' : still
      · exact hs hb hs'
      · have := hb' hs'; simp [e] at this
    have hx' : g'.x ≤ n + 2 := by by_cases ht : g.tmr = 0 <;> simp_all
    refine ⟨by omega, ?_, hst, fun e => by have := copy e; have : n ≤ g'.x := (by by_cases ht : g.tmr = 0; (have := x0 ht; omega); (have := x1 ht; omega)); omega, ?_, ?_⟩
    · by_cases ht : g.tmr = 0
      · cases hh : g.hit
        · have := t1 ht hh; omega
        · have := t0 ht hh; omega
      · have := t2 ht; omega
    · intro e et
      rcases hit e with ⟨a, b⟩ | ⟨a, b | ⟨b, c⟩⟩
      · have := t0 a b; omega
      · exact ⟨by omega, .inl b⟩
      · have := copy c; exact ⟨by omega, .inr ⟨b, by omega⟩⟩
    · intro e et
      rcases hit e with ⟨a, b⟩ | ⟨a, b | ⟨b, c⟩⟩
      · have h1 := (hh0 b a).2; have h2 := x0 a
        rw [ite_eq_right (by omega)] at hn; omega
      · omega
      · have := copy c; omega
  · exact ⟨by omega, tmr, fun _ => x, fun e => by have := @copy; have := @hcp; simp_all, fun e => by simp [hit] at e, fun e => by simp [hit] at e⟩
  · refine ⟨x2, tmr, ?_, fun e => absurd copy e, fun e _ => ?_, fun e _ => ?_⟩
    · intro e; cases hs' : still
      · exact hs hb hs'
      · have := hb' hs'; simp [e] at this
    · have := hit e; omega
    · have := hit e; omega

/-- `a` frames after the start of a backward knock. -/
structure LaneBack (a : Nat) (b : Bool) (g : Lane) : Prop where
  far : (g.x = 0 ∧ b = false) ∨ (2 * a ≤ g.x + 1 ∧
    (g.tmr ≠ 0 → g.x ≤ 99 → a + g.tmr ≤ 67 ∧ 2 * a + 2 * min (48 - g.tmr) (a - 1) ≤ g.x + 1))
  hit : 35 ≤ a → g.hit = true → g.tmr ≠ 0

/-- While the plane is still slower than 16 afterwards. -/
structure LaneFar (b : Bool) (g : Lane) : Prop where
  far : (g.x = 0 ∧ b = false) ∨ (71 ≤ g.x ∧ (g.tmr ≠ 0 → 100 ≤ g.x))
  hit : g.hit = false

theorem lane_back0 {dx y : Nat} {b b' still : Bool} {g g' : Lane}
    (M : LaneMove dx b g y still g') (hg : LaneOK y b' g') (hb : b' = still) : LaneBack 1 b' g' := by
  have ht := hg.tmr
  refine ⟨?_, by omega⟩
  subst hb
  rcases M with ⟨hb, h0, x, hit, tmr, copy, st⟩ | ⟨n, hb, hn, n0, n1, x0, x1, t0, t1, t2, copy, hit, hst'⟩ |
    ⟨hb, c0, x, hit, tmr, copy, st, hn⟩ | ⟨hb, c0, x0, x1, hdx, x, x2, tmr, copy, hit, hst'⟩
  · exact .inl ⟨x, st⟩
  · right; have : 1 ≤ g'.x := by by_cases ht : g.tmr = 0; have := x0 ht; omega; have := x1 ht; omega
    omega
  · exact .inl ⟨x, st⟩
  · right; omega

theorem lane_back {a y0 y : Nat} {b b' still : Bool} {g g' : Lane} (ha : 1 ≤ a) (h : LaneOK y0 b g)
    (B : LaneBack a b g) (M : LaneMove 255 b g y still g') (hb : b' = still) : LaneBack (a + 1) b' g' := by
  obtain ⟨far, hh⟩ := B
  have hh0 := h.hit0; have hcp := h.copy
  subst hb
  rcases M with ⟨hb, h0, x, hit, tmr, copy, st⟩ | ⟨n, hb, hn, n0, n1, x0, x1, t0, t1, t2, copy, hit, hst'⟩ |
    ⟨hb, c0, x, hit, tmr, copy, st, hn⟩ | ⟨hb, c0, x0, x1, hdx, x, x2, tmr, copy, hit, hst'⟩
  · exact ⟨.inl ⟨x, st⟩, fun _ e => by simp [hit] at e⟩
  · have hf : 2 * a ≤ g.x + 1 ∧
        (g.tmr ≠ 0 → g.x ≤ 99 → a + g.tmr ≤ 67 ∧ 2 * a + 2 * min (48 - g.tmr) (a - 1) ≤ g.x + 1) := by
      rcases far with ⟨_, f⟩ | f
      · rw [f] at hb; cases hb
      · exact f
    rw [ite_eq_right (by omega)] at hn
    have hn' : n = g.x + 2 := by omega
    obtain ⟨hf1, hf2⟩ := hf
    by_cases ht : g.tmr = 0
    · have hx := x0 ht
      cases hhit : g.hit
      · have ht' := t1 ht hhit
        refine ⟨.inr ⟨by omega, fun e => absurd ht' e⟩, fun h35 e => ?_⟩
        rcases hit e with ⟨_, c⟩ | ⟨_, c | ⟨c, d⟩⟩
        · simp [hhit] at c
        · omega
        · have := copy d; omega
      · have ht' := t0 ht hhit
        have := (hh0 hhit ht).2
        refine ⟨.inr ⟨by omega, fun _ _ => ?_⟩, fun _ _ => by omega⟩
        omega
    · have hx := x1 ht; have ht' := t2 ht; have hf3 := hf2 ht
      refine ⟨.inr ⟨by omega, fun _ _ => ?_⟩, fun h35 e e0 => ?_⟩
      · have := hf3 (by omega); omega
      · rcases hit e with ⟨c, _⟩ | ⟨_, c | ⟨c, d⟩⟩
        · exact ht c
        · omega
        · have := copy d; have := hf3 (by omega); omega
  · exact ⟨.inl ⟨x, st⟩, fun _ e => by simp [hit] at e⟩
  · omega

theorem lane_far0 {y0 y : Nat} {b b' still : Bool} {g g' : Lane} (h : LaneOK y0 b g)
    (B : LaneBack 35 b g) (M : LaneMove 255 b g y still g') (hb : b' = still) : LaneFar b' g' := by
  have B' := lane_back (by omega) h B M hb
  have hh := B.hit (by omega)
  refine ⟨?_, ?_⟩
  · rcases B'.far with f | ⟨f1, f2⟩
    · exact .inl f
    · refine .inr ⟨by omega, fun e => ?_⟩
      by_cases hx : g'.x ≤ 99
      · have := f2 e hx; omega
      · omega
  · cases e : g'.hit
    · rfl
    · exfalso
      have ht := B'.hit (by omega) e
      obtain ⟨far, _⟩ := B
      rcases M with ⟨hb, h0, x, hit, tmr, copy, st⟩ | ⟨n, hb, hn, n0, n1, x0, x1, t0, t1, t2, copy, hit, hst'⟩ |
        ⟨hb, c0, x, hit, tmr, copy, st, hn⟩ | ⟨hb, c0, x0, x1, hdx, x, x2, tmr, copy, hit, hst'⟩
      · simp [hit] at e
      · have hf : 2 * 35 ≤ g.x + 1 ∧
            (g.tmr ≠ 0 → g.x ≤ 99 → 35 + g.tmr ≤ 67 ∧ 2 * 35 + 2 * min (48 - g.tmr) (35 - 1) ≤ g.x + 1) := by
          rcases far with ⟨_, f⟩ | f
          · rw [f] at hb; cases hb
          · exact f
        rw [ite_eq_right (by omega)] at hn
        rcases hit e with ⟨c, d⟩ | ⟨_, c | ⟨c, d⟩⟩
        · exact hh d c
        · have : n ≤ g'.x := by
            by_cases ht : g.tmr = 0
            · have := x0 ht; omega
            · have := x1 ht; omega
          omega
        · have := copy d
          by_cases ht : g.tmr = 0
          · have := x0 ht; omega
          · have := x1 ht; have := hf.2 ht (by omega); omega
      · simp [hit] at e
      · omega

theorem lane_far {dx y : Nat} {b b' still : Bool} {g g' : Lane} (hdx : dx ≤ 1)
    (B : LaneFar b g) (M : LaneMove dx b g y still g') (hb : b' = still) : LaneFar b' g' := by
  obtain ⟨far, hh⟩ := B
  subst hb
  rcases M with ⟨hb, h0, x, hit, tmr, copy, st⟩ | ⟨n, hb, hn, n0, n1, x0, x1, t0, t1, t2, copy, hit, hst'⟩ |
    ⟨hb, c0, x, hit, tmr, copy, st, hn⟩ | ⟨hb, c0, x0, x1, hdx, x, x2, tmr, copy, hit, hst'⟩
  · exact ⟨.inl ⟨x, st⟩, hit⟩
  · have hf : 71 ≤ g.x ∧ (g.tmr ≠ 0 → 100 ≤ g.x) := by
      rcases far with ⟨_, f⟩ | f
      · rw [f] at hb; cases hb
      · exact f
    rw [ite_eq_right (by omega)] at hn
    have hno : g'.hit = false := by
      cases e : g'.hit
      · rfl
      · exfalso
        rcases hit e with ⟨_, c⟩ | ⟨_, c | ⟨c, d⟩⟩
        · simp [hh] at c
        · by_cases ht : g.tmr = 0
          · have := x0 ht; omega
          · have := x1 ht; omega
        · have := copy d
          by_cases ht : g.tmr = 0
          · have := x0 ht; omega
          · have := x1 ht; have := hf.2 ht; omega
    refine ⟨.inr ?_, hno⟩
    by_cases ht : g.tmr = 0
    · have := x0 ht; have := t1 ht hh; exact ⟨by omega, by omega⟩
    · have := x1 ht; have := hf.2 ht; exact ⟨by omega, by omega⟩
  · exact ⟨.inl ⟨x, st⟩, hit⟩
  · omega

end Barn
