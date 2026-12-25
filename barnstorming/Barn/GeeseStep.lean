import Barn.Geese
/-! # The lanes of geese during one frame of the full rules -/
namespace Barn

def State.lane (s : State) (k : Nat) : Lane := if k = 1 then s.g1 else if k = 2 then s.g2 else s.g3

/-- Lane `k` is flying. -/
def State.fly (s : State) (k : Nat) : Bool := flying s.gf (3 - k)

/-- Lane `k` goes on flying in a frame that starts from `s`. -/
def State.still (W : World) (s : State) (k : Nat) : Bool := s.fly k && !(moveLane W s.dx (s.lane k)).2

theorem moveGeese_lane (W : World) (s : State) (k : Nat) (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    (moveGeese W s).lane k = { (if s.fly k then moveLane W s.dx (s.lane k) else (s.lane k, false)).1 with anim := s.f1 } := by
  rcases hk with rfl | rfl | rfl <;> simp [moveGeese, State.lane, State.fly, flying]

theorem flagBit (b1 b2 b3 : Bool) (n k : Nat) (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    let a := if b3 then n ^^^ 1 else n
    let b := if b2 then a ^^^ 2 else a
    let c := if b1 then b ^^^ 4 else b
    c.testBit (3 - k) = (n.testBit (3 - k) ^^ (if k = 1 then b1 else if k = 2 then b2 else b3)) := by
  have h1 : Nat.testBit 1 0 = true ∧ Nat.testBit 1 1 = false ∧ Nat.testBit 1 2 = false := by decide
  have h2 : Nat.testBit 2 0 = false ∧ Nat.testBit 2 1 = true ∧ Nat.testBit 2 2 = false := by decide
  have h4 : Nat.testBit 4 0 = false ∧ Nat.testBit 4 1 = false ∧ Nat.testBit 4 2 = true := by decide
  obtain ⟨a1, a2, a3⟩ := h1; obtain ⟨b1', b2', b3'⟩ := h2; obtain ⟨c1, c2, c3⟩ := h4
  rcases hk with rfl | rfl | rfl <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp only [Nat.testBit_xor, ite_true, ite_false, Bool.false_eq_true, Nat.reduceSub, Nat.reduceEqDiff, a1, a2, a3,
      b1', b2', b3', c1, c2, c3, Bool.xor_false, Bool.xor_true]

theorem moveGeese_fly (W : World) (G : GooseFacts W) (s : State) (k : Nat) (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    (moveGeese W s).fly k = s.still W k := by
  unfold State.fly State.still State.fly
  rw [flying_testBit, flying_testBit]
  have e : (moveGeese W s).gf =
      (let a := if (if s.gf % 2 = 1 then moveLane W s.dx s.g3 else (s.g3, false)).2 then s.gf ^^^ 1 else s.gf
       let b := if (if s.gf / 2 % 2 = 1 then moveLane W s.dx s.g2 else (s.g2, false)).2 then a ^^^ 2 else a
       if (if s.gf / 4 % 2 = 1 then moveLane W s.dx s.g1 else (s.g1, false)).2 then b ^^^ 4 else b) := by
    unfold moveGeese; dsimp only; rw [G.bit1, G.bit2, G.bit3]
  rw [e]
  have := flagBit (if s.gf / 4 % 2 = 1 then moveLane W s.dx s.g1 else (s.g1, false)).2
    (if s.gf / 2 % 2 = 1 then moveLane W s.dx s.g2 else (s.g2, false)).2
    (if s.gf % 2 = 1 then moveLane W s.dx s.g3 else (s.g3, false)).2 s.gf k hk
  dsimp only at this ⊢
  rw [this]
  rcases hk with rfl | rfl | rfl <;> simp only [ite_true, ite_false, State.lane, Nat.reduceSub, Nat.reduceEqDiff] <;>
    rw [Nat.testBit_eq_decide_div_mod_eq] <;> simp only [Nat.reducePow, Nat.div_one]
  · by_cases h : s.gf / 4 % 2 = 1 <;> simp [h]
  · by_cases h : s.gf / 2 % 2 = 1 <;> simp [h]
  · by_cases h : s.gf % 2 = 1 <;> simp [h]

theorem fly_or (n m k : Nat) (h : flying n k = true) : flying (n ||| m) k = true := by
  rw [flying_testBit] at h ⊢
  rw [Nat.testBit_or, h, Bool.true_or]

theorem launch_fly (W : World) (s : State) (a : Bool) (k : Nat) :
    (s.fly k = true → (launch W s a).fly k = true) ∧ (s.vx < 32 → (launch W s a).fly k = s.fly k) := by
  unfold launch
  by_cases h : 32 ≤ s.vx
  · rw [ite_eq_left h]
    exact ⟨fun e => fly_or _ _ _ e, fun e => absurd h (Nat.not_le.2 e)⟩
  · rw [ite_eq_right h]; exact ⟨id, fun _ => rfl⟩

/-- The geese part of a state. -/
def State.geese (s : State) : Lane × Lane × Lane × Nat := (s.g1, s.g2, s.g3, s.gf)

theorem lane_congr {s t : State} (h : s.geese = t.geese) (k : Nat) : s.lane k = t.lane k ∧ s.fly k = t.fly k := by
  simp only [State.geese, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold State.lane State.fly
  rw [h1, h2, h3, h4]; exact ⟨rfl, rfl⟩

theorem spawn_geese (W : World) (T : State) : (spawn W T).geese = T.geese := by
  unfold spawn; dsimp only; split <;> rfl

theorem scroll_geese (W : World) (T : State) : (scroll W T).geese = T.geese := by
  have h : ∀ s : State, (if s.wide then { s with x0 := narrowX s.xb } else s).geese = s.geese := by
    intro s; split <;> rfl
  unfold scroll; dsimp only
  rw [h]
  split <;> split
  · rw [spawn_geese]; rfl
  · rfl
  · rw [spawn_geese]; rfl
  · rfl

theorem scroll_lanes (W : World) (T : State) (k : Nat) : (scroll W T).lane k = T.lane k ∧ (scroll W T).fly k = T.fly k :=
  lane_congr (scroll_geese W T) k

theorem geese_play (W : World) (G : GooseFacts W) (s : State) (i : Input) (h : Live W s) (k : Nat)
    (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    (draw W (play W s i)).lane k =
        laneStep W k s.dx (s.fly k) (s.lane k) s.f1 s.f2 (play W s i).y (play W s i).pa ∧
      (s.still W k = true → (draw W (play W s i)).fly k = true) ∧
      ((draw W (play W s i)).vx < 32 → (draw W (play W s i)).fly k = s.still W k) ∧
      (draw W (play W s i)).y ≤ (play W s i).y + 1 := by
  have hb := buildings_eq W (pre W s i) i.leftA (core s) (speedX s.f s.vx i.button) h.fin h.left h.wide h.kst h.empty
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨dx, -, hb⟩ := hb
  have hpl := play_eq W s i h
  have hd : ∀ P : State, (draw W P).lane k = drawLane W k P.y P.pa (P.lane k) ∧ (draw W P).fly k = P.fly k ∧
      (draw W P).vx = P.vx ∧ (draw W P).y ≤ P.y + 1 := by
    intro P
    obtain ⟨dc, f1, f2, q, g1, g2, g3, hd⟩ := draw_eq W P
    refine ⟨?_, by rw [hd]; rfl, by rw [hd], by rw [hd]; dsimp only; split <;> omega⟩
    rcases hk with rfl | rfl | rfl <;> unfold draw <;> dsimp only <;> split <;> rfl
  obtain ⟨d1, d2, d3, d4⟩ := hd (play W s i)
  have hms := moveGeese_lane W { s with
    time := s.time + 1, vx := speedX s.f s.vx i.button, vy := speedY s.f s.vy ((i.up || s.tmr ≠ 0) || (i.down || s.tmr ≠ 0)) } k hk
  have hmf := moveGeese_fly W G { s with
    time := s.time + 1, vx := speedX s.f s.vx i.button, vy := speedY s.f s.vy ((i.up || s.tmr ≠ 0) || (i.down || s.tmr ≠ 0)) } k hk
  generalize hB : buildings W (pre W s i) i.leftA = B at hb hpl
  have hBl : B.lane k = (pre W s i).lane k ∧ B.fly k = (pre W s i).fly k ∧ B.f2 = s.f2 := by
    rw [hb]; exact ⟨rfl, rfl, rfl⟩
  generalize hT : moveY (moveX (geeseHits B)
      ((i.up || s.tmr ≠ 0) || (i.down || s.tmr ≠ 0))) (i.up || s.tmr ≠ 0) (i.down || s.tmr ≠ 0) = T at hpl
  have hT1 : T.lane k = (geeseHits B).lane k ∧ T.fly k = B.fly k := by
    rw [← hT, moveY_eq, moveX_eq]; exact ⟨rfl, rfl⟩
  have hsc := scroll_lanes W T k
  have hg : (geeseHits B).lane k = (gooseHit B.f2 (B.lane k)).1 := by
    rcases hk with rfl | rfl | rfl <;> rfl
  have hS1 : (scroll W T).lane k = (gooseHit s.f2 { (if s.fly k then moveLane W s.dx (s.lane k) else (s.lane k, false)).1 with anim := s.f1 }).1 := by
    rw [hsc.1, hT1.1, hg, hBl.1, hBl.2.2]
    exact congrArg (fun g => (gooseHit s.f2 g).1) hms
  have hS2 : (scroll W T).fly k = s.still W k := by
    rw [hsc.2, hT1.2, hBl.2.1]; exact hmf
  have hL := launch_fly W (scroll W T) i.rightA k
  have hLl : (launch W (scroll W T) i.rightA).lane k = (scroll W T).lane k ∧
      (launch W (scroll W T) i.rightA).vx = (scroll W T).vx := by
    obtain ⟨gi, gf, e⟩ := launch_eq W (scroll W T) i.rightA
    rw [e]; exact ⟨rfl, rfl⟩
  rw [d1, d2, d3]
  refine ⟨?_, ?_, ?_, d4⟩
  · unfold laneStep
    rw [hpl, hLl.1, hS1]
  · intro e; rw [hpl]; exact hL.1 (by rw [hS2]; exact e)
  · intro e; rw [hpl] at e ⊢; rw [hL.2 (by rw [← hLl.2]; exact e), hS2]

end Barn
