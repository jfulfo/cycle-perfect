import Barn.Core
/-!
# Facts about the cartridge that the bounds use, and an invariant that keeps all quantities in range
-/
namespace Barn

/-- What the bounds assume about the map, the pictures and the goose tables. -/
structure Facts (W : World) : Prop where
  /-- the game starts on open ground; then a windmill, a barn, and no barn right after it -/
  open0 : W.isBarn 0 = false
  mill1 : W.kind 1 = 3
  barn2 : W.isBarn 2 = true
  noBarn3 : W.isBarn 3 = false
  /-- the next barn is number 4 -/
  barn4 : W.isBarn 4 = true
  /-- the plane can only touch a windmill at x 9 to 35 -/
  millRange : ∀ y x pa wa, W.mill y x pa wa = true → 9 ≤ x ∧ x ≤ 35
  /-- in the three middle columns the windmill reaches up to height 59 -/
  millSolid : ∀ y x pa wa, 59 ≤ y → y ≤ 125 → 25 ≤ x → x ≤ 27 → pa < 3 → wa < 3 → W.mill y x pa wa = true
  /-- a barn is first touched at x 59, and at x 58 by a plane that flies low enough to be counted -/
  barnFront : ∀ y x pa, W.barn y x pa = true → x ≤ 59 ∧ (100 ≤ y → x ≤ 58)

/-- What the core invariants need to know about contacts. -/
structure TouchOK (barn : Nat → Bool) (k : Core → Bool) : Prop where
  front : ∀ d, k d = true → d.x ≤ 59 ∧ (barn d.idx = true → 100 ≤ d.y → d.x ≤ 58)
  mill : ∀ d, k d = true → barn d.idx = false → 9 ≤ d.x ∧ d.x ≤ 35 ∧ d.idx ≠ 0
  solid : ∀ d, d.idx = 1 → 59 ≤ d.y → d.y ≤ 125 → 25 ≤ d.x → d.x ≤ 27 → k d = true

theorem touchOK (W : World) (F : Facts W) (pa wa : Nat) (hpa : pa < 3) (hwa : wa < 3) :
    TouchOK W.isBarn (W.touch pa wa) := by
  have h1 : W.isBarn 1 = false := by simp [World.isBarn, F.mill1]
  constructor
  · intro d h
    unfold World.touch at h
    cases hb : W.isBarn d.idx
    · simp only [hb, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h
      have := F.millRange _ _ _ _ h.2
      exact ⟨by omega, by simp⟩
    · simp only [hb, ite_true, Bool.and_eq_true] at h
      have := F.barnFront _ _ _ h.2
      exact ⟨this.1, fun _ => this.2⟩
  · intro d h hb
    unfold World.touch at h
    simp only [hb, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h
    have := F.millRange _ _ _ _ h.2
    exact ⟨this.1, this.2, by simpa using h.1.1.2⟩
  · intro d h1' h2 h3 h4 h5
    unfold World.touch
    rw [h1', h1]
    simp [F.mill1, F.millSolid _ _ _ _ h2 h3 h4 h5 hpa hwa]
    omega

theorem bump_cases (mill : Bool) (c : Core) (vx : Nat) (a : Bool) :
    (c.tmr ≠ 0 ∧ bump mill c vx a =
      ⟨knockY c.kst c.p c.y, if cKind mill c.kst c.x (knockY c.kst c.p c.y) = 2 then 0 else 4,
        some (if cKind mill c.kst c.x (knockY c.kst c.p c.y) = 2 then 255 else 1), c.tmr - 1,
        cKind mill c.kst c.x (knockY c.kst c.p c.y), c.fall - 1, c.cd - 1, c.left, false⟩) ∨
    (c.tmr = 0 ∧ cNewKnock mill c a = true ∧ bump mill c vx a =
      ⟨c.y, if cKind mill 255 c.x c.y = 2 then 0 else 4, some (if cKind mill 255 c.x c.y = 2 then 255 else 1), 35,
        cKind mill 255 c.x c.y, 70, c.cd - 1, c.left, false⟩) ∨
    (c.tmr = 0 ∧ cNewKnock mill c a = false ∧ c.hit = true ∧ c.cd ≤ 1 ∧ bump mill c vx a =
      ⟨c.y, vx, none, 0, 255, c.fall - 1, 80, if 48 ≤ c.x then c.left - 1 else c.left, true⟩) ∨
    (c.tmr = 0 ∧ cNewKnock mill c a = false ∧ (c.hit = true → 2 ≤ c.cd) ∧ bump mill c vx a =
      ⟨c.y, vx, none, 0, 255, c.fall - 1, c.cd - 1, c.left, c.hit⟩) := by
  unfold bump
  by_cases h : c.tmr = 0
  · right
    rw [ite_eq_right (c := c.tmr ≠ 0) (by simpa using h)]
    cases hk : cNewKnock mill c a
    · right
      simp only [Bool.false_eq_true, ite_false]
      by_cases h2 : c.hit = true ∧ c.cd - 1 = 0
      · left; rw [ite_eq_left h2]; exact ⟨h, trivial, h2.1, by omega, rfl⟩
      · right; rw [ite_eq_right h2]
        refine ⟨h, trivial, fun e => ?_, rfl⟩
        have : ¬ c.cd - 1 = 0 := fun e2 => h2 ⟨e, e2⟩
        omega
    · left; exact ⟨h, rfl, rfl⟩
  · left
    rw [ite_eq_left (c := c.tmr ≠ 0) h]; exact ⟨h, rfl⟩

/-- Everything is in range. -/
structure WF (barn : Nat → Bool) (c : Core) : Prop where
  p : c.p < 2
  ylo : 20 ≤ c.y
  yhi : c.y ≤ 125
  vx : c.vx ≤ 37
  vy : c.vy = 0 ∨ c.vy = 5 ∨ c.vy = 10 ∨ c.vy = 15 ∨ c.vy = 20 ∨ c.vy = 23
  fx : c.fx < 16
  fy : c.fy < 16
  x : c.x ≤ 183
  tmr : c.tmr ≤ 35
  kst : c.tmr ≠ 0 → c.kst ≤ 2
  back : c.tmr ≠ 0 → c.kst = 2 → c.x + c.tmr ≤ 95
  fall : c.tmr ≠ 0 → c.fall = c.tmr + 35
  hit : c.hit = true → c.x ≤ 59 ∧ (barn c.idx = true → 100 ≤ c.y → c.x ≤ 58)
  hmill : c.hit = true → barn c.idx = false → 9 ≤ c.x ∧ c.x ≤ 35 ∧ c.idx ≠ 0
  /-- the plane sinks by itself only at the very start -/
  slow : 10 ≤ c.vx ∨ 31 + c.p ≤ c.fall + 2 * c.vx ∨ c.idx = 0 ∨ (c.idx = 1 ∧ 150 + c.p ≤ c.x + 2 * c.vx)
  cd : c.cd ≤ 80

theorem speedX_bounds (f v : Nat) (b : Bool) (h : v ≤ 37) :
    speedX f v b ≤ 37 ∧ speedX f v b ≤ v + (1 - f % 2) ∧ v ≤ speedX f v b + (1 - f % 2) ∧
    (v < 24 → speedX f v b = v + (1 - f % 2)) := by
  unfold speedX
  (repeat' split) <;> omega

theorem gain_bounds (v : Nat) (b : Bool) : gain v b ≤ v ∧ v ≤ gain v b + v / 16 := by
  unfold gain; split <;> omega

theorem speedY_mem (f v : Nat) (b : Bool) (h : v = 0 ∨ v = 5 ∨ v = 10 ∨ v = 15 ∨ v = 20 ∨ v = 23) :
    speedY f v b = 0 ∨ speedY f v b = 5 ∨ speedY f v b = 10 ∨ speedY f v b = 15 ∨ speedY f v b = 20 ∨
    speedY f v b = 23 := by
  unfold speedY
  split
  · exact h
  · split <;> omega

/-- How far the plane moves in one frame. -/
theorem dx_cases (barn : Nat → Bool) (c : Core) (i : Pad) (g : Bool) (h : WF barn c) :
    ((cBump barn c i).tmr = 0 ∧ cDx barn c i g = cE barn c i g / 16 ∧ cE barn c i g ≤ 52 ∧
        cVx barn c i g ≤ 37) ∨
    ((cBump barn c i).tmr ≠ 0 ∧ (cBump barn c i).kst = 2 ∧ cDx barn c i g = 255 ∧ (cBump barn c i).vx = 0) ∨
    ((cBump barn c i).tmr ≠ 0 ∧ (cBump barn c i).kst ≤ 1 ∧ cDx barn c i g = 1 ∧ (cBump barn c i).vx = 4) := by
  have hs := speedX_bounds c.p c.vx i.button h.vx
  have hfx := h.fx
  have hg := gain_bounds (cVx barn c i g) (cHeld c i)
  have hk2 : ∀ m k x y, k ≤ 2 ∨ k = 255 → cKind m k x y ≤ 2 := by
    intro m k x y hk; unfold cKind; (repeat' split) <;> omega
  have hv : (cBump barn c i).vx ≤ 37 := by
    unfold cBump
    rcases bump_cases (!barn c.idx) c (speedX c.p c.vx i.button) i.leftA with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, _, e⟩ <;>
      rw [e] <;> dsimp only <;> (try split) <;> omega
  have hv' : cVx barn c i g ≤ 37 := by unfold cVx; split <;> omega
  by_cases ht : (cBump barn c i).tmr = 0
  · left
    refine ⟨ht, by unfold cDx; rw [ite_eq_left ht], ?_, hv'⟩
    unfold cE; omega
  · right
    have hd : cDx barn c i g = (cBump barn c i).mv.getD 0 := by unfold cDx; rw [ite_eq_right ht]
    rw [hd]
    unfold cBump at ht ⊢
    rcases bump_cases (!barn c.idx) c (speedX c.p c.vx i.button) i.leftA with ⟨h1, e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, _, e⟩
    · rw [e]; dsimp only
      have := hk2 (!barn c.idx) c.kst c.x (knockY c.kst c.p c.y) (.inl (h.kst h1))
      by_cases h2 : cKind (!barn c.idx) c.kst c.x (knockY c.kst c.p c.y) = 2
      · left; simp only [h2, ite_true]; simp; rw [e] at ht; exact ht
      · right; simp only [h2, ite_false]; refine ⟨by rw [e] at ht; exact ht, by omega, ?_, ?_⟩ <;> simp
    · rw [e]; dsimp only
      have := hk2 (!barn c.idx) 255 c.x c.y (.inr rfl)
      by_cases h2 : cKind (!barn c.idx) 255 c.x c.y = 2
      · left; simp [h2]
      · right; simp only [h2, ite_false]; refine ⟨by omega, by omega, ?_, ?_⟩ <;> simp
    · exact absurd (by rw [e]) ht
    · exact absurd (by rw [e]) ht

/-- The three ways in which the present object can move. -/
theorem move_cases (barn : Nat → Bool) (c : Core) (i : Pad) (g : Bool) (h : WF barn c) :
    (cDx barn c i g ≤ 3 ∧ cDx barn c i g ≤ c.x ∧ ¬ 240 ≤ cN barn c i g ∧
      (cMove barn c i g).x = c.x - cDx barn c i g ∧ (cMove barn c i g).idx = c.idx ∧
      (cMove barn c i g).hit = (cBump barn c i).hit) ∨
    (cDx barn c i g ≤ 3 ∧ c.x < cDx barn c i g ∧
      (cMove barn c i g).x = (if barn ((c.idx + 1) % 64) then 183 else 159) ∧
      (cMove barn c i g).idx = (c.idx + 1) % 64 ∧ (cMove barn c i g).hit = false) ∨
    (cDx barn c i g = 255 ∧ (cBump barn c i).tmr ≠ 0 ∧ (cBump barn c i).kst = 2 ∧ (cMove barn c i g).x = c.x + 1 ∧
      (cMove barn c i g).idx = c.idx ∧ (cMove barn c i g).hit = (cBump barn c i).hit) := by
  have hx := h.x
  have hd := dx_cases barn c i g h
  by_cases h3 : cDx barn c i g = 255
  · right; right
    have hn : cN barn c i g = c.x + 1 := by unfold cN; omega
    refine ⟨h3, by omega, by omega, ?_, ?_, ?_⟩ <;> unfold cMove <;> dsimp only <;> rw [hn]
    · rw [ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega)]
    · simp [show ¬ 240 ≤ c.x + 1 by omega]
  · have h4 : cDx barn c i g ≤ 3 := by omega
    by_cases h5 : cDx barn c i g ≤ c.x
    · left
      have hn : cN barn c i g = c.x - cDx barn c i g := by unfold cN; omega
      refine ⟨h4, h5, by omega, ?_, ?_, ?_⟩ <;> unfold cMove <;> dsimp only <;> rw [hn]
      · rw [ite_eq_right (by omega)]
      · rw [ite_eq_right (by omega)]
      · simp [show ¬ 240 ≤ c.x - cDx barn c i g by omega]
    · right; left
      have hn : 240 ≤ cN barn c i g := by unfold cN; omega
      refine ⟨h4, by omega, ?_, ?_, ?_⟩ <;> unfold cMove <;> dsimp only
      · rw [ite_eq_left hn]
      · rw [ite_eq_left hn]
      · simp [hn]

theorem cMoveY_range (y d : Nat) (u v : Bool) : 20 ≤ cMoveY y d u v ∧ cMoveY y d u v ≤ 125 := by
  unfold cMoveY; dsimp only; omega

theorem step_y (barn : Nat → Bool) (c : Core) (i : Pad) (h : WF barn c) (hl : c.left ≠ 0) :
    20 ≤ cY barn c i ∧ cY barn c i ≤ 125 := by
  have hm := cMoveY_range (cBump barn c i).y ((cVy c i + c.fy) / 16) (cUp c i) (cDown c i)
  have h1 := h.ylo
  have h2 := h.yhi
  unfold cY
  by_cases h0 : (cBump barn c i).left = 0
  · rw [ite_eq_left h0]
    unfold cBump at h0 ⊢
    rcases bump_cases (!barn c.idx) c (speedX c.p c.vx i.button) i.leftA with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, _, e⟩ <;>
      rw [e] at h0 ⊢ <;> dsimp only at h0 ⊢ <;> omega
  · rw [ite_eq_right h0]; exact hm

/-- What happens at a building, in words that `omega` understands. -/
inductive BumpFacts (barn : Nat → Bool) (c : Core) (i : Pad) (b : Bump) : Prop
  /-- a knock goes on -/
  | going (h : c.tmr ≠ 0) (tmr : b.tmr = c.tmr - 1) (kst : b.kst = c.kst) (fall : b.fall = c.fall - 1)
      (cd : b.cd = c.cd - 1) (left : b.left = c.left) (hit : b.hit = false) (vx2 : c.kst = 2 → b.vx = 0)
      (vx1 : c.kst ≠ 2 → b.vx = 4) (y : b.y = knockY c.kst c.p c.y)
  /-- a knock starts -/
  | knock (h : c.tmr = 0) (hhit : c.hit = true) (tmr : b.tmr = 35) (kst : b.kst ≤ 2)
      (back : barn c.idx = true → (b.kst = 2 ↔ 57 ≤ c.x)) (mill : barn c.idx = false → (b.kst = 2 ↔ 32 ≤ c.x))
      (limit : barn c.idx = true → 12 ≤ c.x ∧ c.y < barnLimit i.leftA)
      (fall : b.fall = 70) (cd : b.cd = c.cd - 1) (left : b.left = c.left) (hit : b.hit = false)
      (vx2 : b.kst = 2 → b.vx = 0) (vx1 : b.kst ≠ 2 → b.vx = 4) (y : b.y = c.y)
  /-- a touch that sets the cooldown, and counts if the plane is still in front -/
  | touch (h : c.tmr = 0) (hhit : c.hit = true) (hcd : c.cd ≤ 1) (hb : barn c.idx = true)
      (limit : c.x < 12 ∨ barnLimit i.leftA ≤ c.y) (tmr : b.tmr = 0) (kst : b.kst = 255) (fall : b.fall = c.fall - 1)
      (cd : b.cd = 80) (score : 48 ≤ c.x → b.left = c.left - 1) (miss : c.x < 48 → b.left = c.left)
      (hit : b.hit = true) (vx : b.vx = speedX c.p c.vx i.button) (y : b.y = c.y)
  /-- nothing -/
  | free (h : c.tmr = 0) (hhit : c.hit = true → 2 ≤ c.cd ∧ barn c.idx = true ∧ (c.x < 12 ∨ barnLimit i.leftA ≤ c.y))
      (tmr : b.tmr = 0) (kst : b.kst = 255) (fall : b.fall = c.fall - 1) (cd : b.cd = c.cd - 1)
      (left : b.left = c.left) (hit : b.hit = c.hit) (vx : b.vx = speedX c.p c.vx i.button) (y : b.y = c.y)

theorem noKnock (mill : Bool) (c : Core) (a : Bool) (h : cNewKnock mill c a = false) (hh : c.hit = true) :
    mill = false ∧ (c.x < 12 ∨ barnLimit a ≤ c.y) := by
  unfold cNewKnock at h
  simp only [hh, Bool.true_and, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
  exact ⟨h.1, by omega⟩

theorem bump_facts (barn : Nat → Bool) (c : Core) (i : Pad) (h : WF barn c) : BumpFacts barn c i (cBump barn c i) := by
  unfold cBump
  rcases bump_cases (!barn c.idx) c (speedX c.p c.vx i.button) i.leftA with ⟨h1, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, h3, h4, e⟩ | ⟨h1, h2, h3, e⟩ <;>
    rw [e]
  · have hk : ∀ y, cKind (!barn c.idx) c.kst c.x y = c.kst := by
      intro y; unfold cKind; rw [ite_eq_right (by have := h.kst h1; omega)]
    refine .going h1 rfl (hk _) rfl rfl rfl rfl ?_ ?_ rfl <;> intro h2 <;> simp only [hk] <;> simp [h2]
  · have hh : c.hit = true := by unfold cNewKnock at h2; simp at h2; exact h2.1
    have hk : cKind (!barn c.idx) 255 c.x c.y ≤ 2 := by unfold cKind; (repeat' split) <;> omega
    refine .knock h1 hh rfl hk ?_ ?_ ?_ rfl rfl rfl rfl ?_ ?_ rfl
    · intro hb; simp only [cKind, hb]; simp; split <;> simp_all <;> split <;> omega
    · intro hb; simp only [cKind, hb]; simp
    · intro hb; unfold cNewKnock at h2; simp [hb] at h2; exact h2.2
    · intro h3; simp only at h3; simp [h3]
    · intro h3; simp only at h3; simp [h3]
  · have hn := noKnock _ _ _ h2 h3
    refine .touch h1 h3 h4 (by simpa using hn.1) hn.2 rfl rfl rfl rfl ?_ ?_ rfl rfl rfl
    · intro h5; simp [h5]
    · intro h5; simp only; rw [ite_eq_right (by omega)]
  · refine .free h1 ?_ rfl rfl rfl rfl rfl rfl rfl rfl
    intro h4
    have hn := noKnock _ _ _ h2 h4
    exact ⟨h3 h4, by simpa using hn.1, hn.2⟩

/-- The speed after a frame. -/
theorem vx_facts (barn : Nat → Bool) (c : Core) (i : Pad) (g : Bool) :
    (g = true ∧ cVx barn c i g = 16) ∨ (g = false ∧ cVx barn c i g = (cBump barn c i).vx) := by
  unfold cVx; cases g <;> simp

theorem step_slow (barn : Nat → Bool) (h0 : barn 0 = false) (c : Core) (i : Pad) (g : Bool) (h : WF barn c) (hidx : c.idx < 64) :
    10 ≤ cVx barn c i g ∨ 31 + (1 - c.p) ≤ (cBump barn c i).fall + 2 * cVx barn c i g ∨
      (cMove barn c i g).idx = 0 ∨
      ((cMove barn c i g).idx = 1 ∧ 150 + (1 - c.p) ≤ (cMove barn c i g).x + 2 * cVx barn c i g) := by
  have hp := h.p
  have hs := speedX_bounds c.p c.vx i.button h.vx
  have hv := vx_facts barn c i g
  have hsl := h.slow
  have hgb := gain_bounds (cVx barn c i g) (cHeld c i)
  have hfx := h.fx
  have hM := move_cases barn c i g h
  have hD := dx_cases barn c i g h
  have hE : cE barn c i g = gain (cVx barn c i g) (cHeld c i) + c.fx := rfl
  rcases bump_facts barn c i h with
    ⟨h1, tmr, kst, fall, _, _, _, vx2, vx1, _⟩ | ⟨h1, _, tmr, kst, _, _, _, fall, _, _, _, vx2, vx1, _⟩ |
    ⟨h1, hhit, _, hbb, _, tmr, _, fall, _, _, _, _, vx, _⟩ | ⟨h1, _, tmr, _, fall, _, _, _, vx, _⟩
  · have := h.fall h1; omega
  · omega
  · have := h.hit hhit
    have : c.idx ≠ 0 := fun e => by rw [e, h0] at hbb; cases hbb
    omega
  · rcases hsl with hsl | hsl | hsl | ⟨hsl, hsx⟩
    · omega
    · omega
    · rcases hM with hM | hM | hM
      · omega
      · obtain ⟨_, _, hx, hi, _⟩ := hM
        rw [hsl] at hx hi
        by_cases h10 : 10 ≤ cVx barn c i g
        · exact .inl h10
        · right; right; right
          refine ⟨by omega, ?_⟩
          split at hx <;> omega
      · omega
    · by_cases h10 : 10 ≤ cVx barn c i g
      · exact .inl h10
      · rcases hM with hM | hM | hM <;> omega

theorem back_x (barn : Nat → Bool) (c : Core) (i : Pad) (h : WF barn c) (_ : (cBump barn c i).tmr ≠ 0)
    (h2 : (cBump barn c i).kst = 2) : c.x + 1 + (cBump barn c i).tmr ≤ 95 := by
  rcases bump_facts barn c i h with ⟨h3, tmr, kst, _⟩ | ⟨_, hh, tmr, _⟩ | ⟨_, _, _, _, _, tmr, _⟩ | ⟨_, _, tmr, _⟩
  · have := h.back h3 (by omega); omega
  · have := (h.hit hh).1; omega
  · omega
  · omega

theorem step_wf (barn : Nat → Bool) (h0 : barn 0 = false) (c : Core) (i : Pad) (g : Bool) (k : Core → Bool)
    (T : TouchOK barn k) (h : WF barn c) (hl : c.left ≠ 0) (hidx : c.idx < 64) :
    WF barn (cstep barn c i g k) ∧ (cstep barn c i g k).idx < 64 ∧
      (((cBump barn c i).fall = 0 ∧ cVx barn c i g < 10) → k (cMove barn c i g) = false) := by
  have hslow := step_slow barn h0 c i g h hidx
  have hp := h.p
  have hB := bump_facts barn c i h
  have hM := move_cases barn c i g h
  have hD := dx_cases barn c i g h
  have hY := step_y barn c i h hl
  have hv := vx_facts barn c i g
  have hs := speedX_bounds c.p c.vx i.button h.vx
  have hf := T.front (cMove barn c i g)
  have hm := T.mill (cMove barn c i g)
  have hvy := speedY_mem c.p c.vy (cHeld c i) h.vy
  have hidx' : (cMove barn c i g).idx < 64 := by omega
  -- a plane that touches does not sink
  have hsink : ((cBump barn c i).fall = 0 ∧ cVx barn c i g < 10) → k (cMove barn c i g) = false := by
    intro ⟨h1, h2⟩
    cases hk : k (cMove barn c i g)
    · rfl
    · have h3 := (hf hk).1
      cases hb : barn (cMove barn c i g).idx
      · have := hm hk hb; omega
      · have hne : (cMove barn c i g).idx ≠ 0 := fun e => by rw [e, h0] at hb; cases hb
        omega
  have hyle : (cMove barn c i g).y = cY barn c i := rfl
  refine ⟨?_, hidx', hsink⟩
  have hyeq : (cstep barn c i g k).y =
      if (cBump barn c i).fall = 0 ∧ cVx barn c i g < 10 ∧ cY barn c i < 125 then cY barn c i + 1 else cY barn c i := rfl
  have hhit : (cstep barn c i g k).hit = ((cMove barn c i g).hit || k (cMove barn c i g)) := rfl
  have htmr : (cBump barn c i).tmr ≤ 35 := by
    have h7 := h.tmr
    cases hB
    · omega
    · omega
    · omega
    · omega
  have hx183 : (cMove barn c i g).x ≤ 183 := by
    have := h.x
    have hbk := back_x barn c i h
    rcases hM with hM | hM | hM
    · omega
    · obtain ⟨_, _, hx, _⟩ := hM; rw [hx]; split <;> omega
    · have := hbk hM.2.1 hM.2.2.1; omega
  -- a latch that was already set
  have hold : (cMove barn c i g).hit = true → (cMove barn c i g).x ≤ 58 ∧ barn (cMove barn c i g).idx = true := by
    intro hh
    have hlim : 100 ≤ barnLimit i.leftA := by unfold barnLimit; split <;> omega
    have key : c.hit = true → (c.x < 12 ∨ barnLimit i.leftA ≤ c.y) → barn c.idx = true → c.x ≤ 58 := by
      intro h1 h2 h3; have := (h.hit h1).2 h3; omega
    rcases hM with ⟨_, _, _, hx, hi, hh'⟩ | ⟨_, _, _, _, hh'⟩ | ⟨_, h2, _, _, _, hh'⟩
    · rw [hh'] at hh
      rw [hx, hi]
      rcases hB with ⟨_, _, _, _, _, _, e, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, e, _⟩ |
        ⟨_, h1, _, h3, h4, _⟩ | ⟨_, h4, _, _, _, _, _, e, _⟩
      · rw [e] at hh; cases hh
      · rw [e] at hh; cases hh
      · exact ⟨by have := key h1 h4 h3; omega, h3⟩
      · rw [e] at hh
        have h5 := h4 hh
        have h6 := key hh h5.2.2 h5.2.1
        exact ⟨by omega, h5.2.1⟩
    · rw [hh'] at hh; cases hh
    · rw [hh'] at hh
      rcases hB with ⟨_, _, _, _, _, _, e, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, e, _⟩ |
        ⟨_, _, _, _, _, h5, _⟩ | ⟨_, _, h5, _⟩
      · rw [e] at hh; cases hh
      · rw [e] at hh; cases hh
      · exact absurd h5 h2
      · exact absurd h5 h2
  constructor
  · show 1 - c.p < 2; omega
  · rw [hyeq]; split <;> omega
  · rw [hyeq]; split <;> omega
  · show cVx barn c i g ≤ 37; cases hB <;> omega
  · exact hvy
  · show (if (cBump barn c i).tmr = 0 then cE barn c i g % 16 else c.fx) < 16
    have h7 := h.fx
    split
    · exact Nat.mod_lt _ (by decide)
    · exact h7
  · show (_ % 16) < 16; omega
  · exact hx183
  · exact htmr
  · show (cBump barn c i).tmr ≠ 0 → (cBump barn c i).kst ≤ 2
    have := h.kst; cases hB <;> omega
  · show (cBump barn c i).tmr ≠ 0 → (cBump barn c i).kst = 2 → (cMove barn c i g).x + (cBump barn c i).tmr ≤ 95
    intro h1 h2
    have := back_x barn c i h h1 h2
    omega
  · show (cBump barn c i).tmr ≠ 0 → (cBump barn c i).fall = (cBump barn c i).tmr + 35
    have := h.fall; cases hB <;> omega
  · rw [hhit]
    intro hh
    show (cMove barn c i g).x ≤ 59 ∧ (barn (cMove barn c i g).idx = true → 100 ≤ (cstep barn c i g k).y → (cMove barn c i g).x ≤ 58)
    rw [Bool.or_eq_true] at hh
    rcases hh with hh | hh
    · have := hold hh; exact ⟨by omega, fun _ _ => this.1⟩
    · refine ⟨(hf hh).1, fun hb hy => ?_⟩
      have : (cstep barn c i g k).y = cY barn c i := by
        rw [hyeq, ite_eq_right]
        intro h3; rw [hsink ⟨h3.1, h3.2.1⟩] at hh; cases hh
      exact (hf hh).2 hb (by rw [hyle]; omega)
  · rw [hhit]
    intro hh hb
    have hb : barn (cMove barn c i g).idx = false := hb
    rw [Bool.or_eq_true] at hh
    rcases hh with hh | hh
    · have := (hold hh).2; rw [hb] at this; cases this
    · exact hm hh hb
  · show 10 ≤ cVx barn c i g ∨ _
    rcases hslow with h1 | h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (.inl h1))
    · exact .inr (.inr (.inr h1))
  · show (cBump barn c i).cd ≤ 80
    have := h.cd; cases hB <;> omega

end Barn
