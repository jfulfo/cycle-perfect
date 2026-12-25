import Barn.Rules
/-!
# The part of the state that decides when barns are counted

`Core` leaves out geese, animation, clock and sound.  `core_frame`: a frame of the full rules acts on the core like
`cstep`, where two bits come from outside: `g`, "a goose hit is registered in this frame", and `k`, "the plane touches
the present building in the picture of this frame".
-/
namespace Barn

structure Core where
  p : Nat        -- parity of the frame counter
  y : Nat
  vy : Nat
  vx : Nat
  fx : Nat
  fy : Nat
  x : Nat        -- x of the present object
  idx : Nat
  hit : Bool
  tmr : Nat
  kst : Nat
  fall : Nat
  cd : Nat
  left : Nat
deriving DecidableEq, Repr

/-- The present object is a barn. -/
def World.isBarn (W : World) (i : Nat) : Bool := !(W.kind i == 0 || W.kind i % 2 == 1)

def core (s : State) : Core :=
  { p := s.f % 2, y := s.y, vy := s.vy, vx := s.vx, fx := s.fx, fy := s.fy,
    x := if s.wide then s.xb else s.x0, idx := s.idx, hit := s.hit, tmr := s.tmr, kst := s.kst, fall := s.fall,
    cd := s.cd, left := s.left }

/-- What the core needs to know about the player's keys. -/
structure Pad where
  up : Bool
  down : Bool
  button : Bool
  leftA : Bool
deriving DecidableEq

def Input.pad (i : Input) : Pad := ⟨i.up, i.down, i.button, i.leftA⟩

/-! ### Outcome of the contact with a building -/

/-- Result of the contact stage: height, speed, forced move (if any), knock timer and kind, `fall`, cooldown, barns, latch. -/
structure Bump where
  y : Nat
  vx : Nat
  mv : Option Nat
  tmr : Nat
  kst : Nat
  fall : Nat
  cd : Nat
  left : Nat
  hit : Bool

def cKind (mill : Bool) (kst x y : Nat) : Nat :=
  if 128 ≤ kst then
    if mill then (if x < 32 then 0 else 2) else if 57 ≤ x then 2 else if y < 90 then 0 else 1
  else kst

def cNewKnock (mill : Bool) (c : Core) (leftA : Bool) : Bool :=
  c.hit && (mill || (decide (12 ≤ c.x) && decide (c.y < barnLimit leftA)))

/-- `vx` is the speed after the button has been read; `c` holds the values from before the frame. -/
def bump (mill : Bool) (c : Core) (vx : Nat) (leftA : Bool) : Bump :=
  if c.tmr ≠ 0 then
    let y := knockY c.kst c.p c.y
    let k := cKind mill c.kst c.x y
    ⟨y, if k = 2 then 0 else 4, some (if k = 2 then 255 else 1), c.tmr - 1, k, c.fall - 1, c.cd - 1, c.left, false⟩
  else if cNewKnock mill c leftA then
    let k := cKind mill 255 c.x c.y
    ⟨c.y, if k = 2 then 0 else 4, some (if k = 2 then 255 else 1), 35, k, 70, c.cd - 1, c.left, false⟩
  else if c.hit = true ∧ c.cd - 1 = 0 then
    ⟨c.y, vx, none, 0, 255, c.fall - 1, 80, if 48 ≤ c.x then c.left - 1 else c.left, true⟩
  else ⟨c.y, vx, none, 0, 255, c.fall - 1, c.cd - 1, c.left, c.hit⟩

/-- Height after the vertical move. -/
def cMoveY (y dy : Nat) (up down : Bool) : Nat :=
  let y := if down then y + dy else y
  let y := if up then (y + 256 - dy) % 256 else y
  min 125 (max 20 y)

def cUp (c : Core) (i : Pad) : Bool := i.up || c.tmr ≠ 0
def cDown (c : Core) (i : Pad) : Bool := i.down || c.tmr ≠ 0
def cHeld (c : Core) (i : Pad) : Bool := cUp c i || cDown c i
def cVy (c : Core) (i : Pad) : Nat := speedY c.p c.vy (cHeld c i)

section
variable (barn : Nat → Bool) (c : Core) (i : Pad) (g : Bool)

def cBump : Bump := bump (!barn c.idx) c (speedX c.p c.vx i.button) i.leftA
def cVx : Nat := if g then 16 else (cBump barn c i).vx
/-- Sixteenths moved forward in this frame, with what was left over. -/
def cE : Nat := gain (cVx barn c i g) (cHeld c i) + c.fx
def cDx : Nat := if (cBump barn c i).tmr = 0 then cE barn c i g / 16 else (cBump barn c i).mv.getD 0
def cN : Nat := (c.x + 256 - cDx barn c i g) % 256
def cY : Nat := if (cBump barn c i).left = 0 then (cBump barn c i).y
  else cMoveY (cBump barn c i).y ((cVy c i + c.fy) / 16) (cUp c i) (cDown c i)

/-- The core after all moves, before the picture. -/
def cMove : Core :=
  { p := c.p, y := cY barn c i, vy := cVy c i, vx := cVx barn c i g,
    fx := if (cBump barn c i).tmr = 0 then cE barn c i g % 16 else c.fx, fy := (cVy c i + c.fy) % 16,
    x := if 240 ≤ cN barn c i g then (if barn ((c.idx + 1) % 64) then 183 else 159) else cN barn c i g,
    idx := if 240 ≤ cN barn c i g then (c.idx + 1) % 64 else c.idx,
    hit := !decide (240 ≤ cN barn c i g) && (cBump barn c i).hit, tmr := (cBump barn c i).tmr,
    kst := (cBump barn c i).kst, fall := (cBump barn c i).fall, cd := (cBump barn c i).cd,
    left := (cBump barn c i).left }

/-- One frame.  `barn`: is the object with a given number a barn?  `k` answers "contact?" for the new position. -/
def cstep (k : Core → Bool) : Core :=
  let d := cMove barn c i g
  { d with p := 1 - c.p, hit := d.hit || k d, y := if d.fall = 0 ∧ d.vx < 10 ∧ d.y < 125 then d.y + 1 else d.y }
end

/-- A goose hit is registered in the next frame. -/
def Lane.reg (g : Lane) : Bool := g.tmr == 0 && g.hit
def State.reg (s : State) : Bool := s.g1.reg || s.g2.reg || s.g3.reg

/-- A game in progress. -/
structure Live (W : World) (s : State) : Prop where
  on : s.on = true
  over : s.over = false
  quiet : s.quiet < 128
  time : s.time < timeLimit
  fin : s.fin = false
  left : s.left ≠ 0
  wide : s.wide = W.isBarn s.idx
  kst : s.tmr ≠ 0 → s.kst < 128
  empty : W.kind s.idx = 0 → s.hit = false

theorem isBarn_true {W : World} {i : Nat} (h : W.isBarn i = true) : W.kind i ≠ 0 ∧ W.kind i % 2 = 0 := by
  simp [World.isBarn] at h; omega

theorem isBarn_false {W : World} {i : Nat} (h : W.isBarn i = false) : W.kind i = 0 ∨ W.kind i % 2 = 1 := by
  simp [World.isBarn] at h
  by_cases h0 : W.kind i = 0
  · exact .inl h0
  · exact .inr (by have := h h0; omega)

/-! ### Stage by stage -/

theorem reg_moveLane (W : World) (dx : Nat) (g : Lane) :
    (moveLane W dx g).1.hit = g.hit ∧ (moveLane W dx g).1.tmr = g.tmr := by
  unfold moveLane; dsimp only
  constructor <;> (repeat' split) <;> rfl

theorem gooseHit_reg (f2 : Nat) (g : Lane) : (gooseHit f2 g).2 = g.reg := by
  unfold gooseHit Lane.reg
  by_cases h : g.tmr = 0
  · cases hh : g.hit <;> simp [h]
  · by_cases hx : g.x = 0 <;> simp [h, hx]

theorem moveGeese_reg (W : World) (s : State) : (moveGeese W s).reg = s.reg := by
  have h : ∀ (b : Bool) (g : Lane),
      Lane.reg { (if b then moveLane W s.dx g else (g, false)).1 with anim := s.f1 } = g.reg := by
    intro b g
    cases b
    · rfl
    · simp only [Lane.reg, ite_true, (reg_moveLane W s.dx g).1, (reg_moveLane W s.dx g).2]
  have h1 := h (decide (s.gf / 4 % 2 = 1)) s.g1
  have h2 := h (decide (s.gf / 2 % 2 = 1)) s.g2
  have h3 := h (decide (s.gf % 2 = 1)) s.g3
  simp only [decide_eq_true_eq] at h1 h2 h3
  simp only [State.reg, moveGeese, h1, h2, h3]

/-- The touch test in terms of the core. -/
def World.touch (W : World) (pa wa : Nat) (c : Core) : Bool :=
  if W.isBarn c.idx then decide (c.x < 184) && W.barn c.y c.x pa
  else decide (c.x < 160) && c.idx ≠ 0 && W.kind c.idx == 3 && W.mill c.y c.x pa wa

theorem contact_eq (W : World) (s : State) (h : s.wide = W.isBarn s.idx) :
    contact W s = W.touch s.pa s.wa (core s) := by
  unfold contact World.touch core
  rw [h]
  cases W.isBarn s.idx <;> simp

theorem knockKind_eq (W : World) (s : State) (hw : s.wide = W.isBarn s.idx) (h : s.kst < 128 ∨ W.kind s.idx ≠ 0) :
    knockKind W s = cKind (!W.isBarn s.idx) s.kst (if s.wide then s.xb else s.x0) s.y := by
  unfold knockKind cKind
  by_cases hk : 128 ≤ s.kst
  · have h0 : W.kind s.idx ≠ 0 := by rcases h with h | h; omega; exact h
    rw [ite_eq_left hk, ite_eq_left hk, hw]
    cases hb : W.isBarn s.idx
    · have := isBarn_false hb
      simp [show W.kind s.idx % 2 = 1 by omega]
    · have := isBarn_true hb
      simp [show ¬ W.kind s.idx % 2 = 1 by omega]
  · rw [ite_eq_right hk, ite_eq_right hk]

theorem newKnock_eq (W : World) (s : State) (a : Bool) (hw : s.wide = W.isBarn s.idx)
    (h : W.kind s.idx = 0 → s.hit = false) (c : Core) (h2 : c.y = s.y) (h3 : c.x = if s.wide then s.xb else s.x0)
    (h5 : c.hit = s.hit) : newKnock W s a = cNewKnock (!W.isBarn s.idx) c a := by
  unfold newKnock cNewKnock
  rw [h2, h3, h5, hw]
  cases hh : s.hit
  · rfl
  · have h0 : W.kind s.idx ≠ 0 := fun e => by simp [h e] at hh
    cases hb : W.isBarn s.idx
    · have := isBarn_false hb
      simp [show W.kind s.idx % 2 = 1 by omega]
    · have := isBarn_true hb
      simp [show W.kind s.idx % 2 = 0 by omega]

/-- The contact stage only touches these fields. -/
def bumped (s : State) (b : Bump) (dx : Nat) : State :=
  { s with y := b.y, vx := b.vx, tmr := b.tmr, kst := b.kst, fall := b.fall, cd := b.cd, left := b.left,
           hit := b.hit, dx := dx, fin := b.left == 0 }

def Bumped (s : State) (b : Bump) (t : State) : Prop :=
  ∃ dx, (b.tmr ≠ 0 → dx = b.mv.getD 0) ∧
  t = bumped s b dx

theorem buildings_eq (W : World) (s : State) (leftA : Bool) (c : Core) (vx : Nat) (hf : s.fin = false)
    (hl : s.left ≠ 0) (hw : s.wide = W.isBarn s.idx) (hks : s.tmr ≠ 0 → s.kst < 128)
    (he : W.kind s.idx = 0 → s.hit = false) (hvx : s.vx = vx)
    (h1 : c.p = s.f % 2) (h2 : c.y = s.y) (h3 : c.x = if s.wide then s.xb else s.x0) (h4 : c.idx = s.idx)
    (h5 : c.hit = s.hit) (h6 : c.tmr = s.tmr) (h7 : c.kst = s.kst) (h8 : c.fall - 1 = s.fall)
    (h9 : c.cd - 1 = s.cd) (h10 : c.left = s.left) :
    Bumped s (bump (!W.isBarn c.idx) c vx leftA) (buildings W s leftA) := by
  have hfl : s.fin = (s.left == 0) := by simp [hf, hl]
  unfold buildings bump Bumped bumped
  by_cases ht : s.tmr = 0
  · have hct : c.tmr = 0 := by omega
    rw [ite_eq_right (c := s.tmr ≠ 0) (by simpa using ht), ite_eq_right (c := c.tmr ≠ 0) (by simpa using hct)]
    dsimp only
    have hn := newKnock_eq W { s with kst := 255 } leftA hw he c h2 h3 h5
    rw [h4, ← hn]
    cases hnk : newKnock W { s with kst := 255 } leftA
    · simp only [Bool.false_eq_true, ite_false, h5, h9]
      cases hh : s.hit
      · refine ⟨s.dx, by simp, ?_⟩
        simp [h2, h8, h10, ← hvx, ht, ← hfl]
      · simp only [true_and, ite_true]
        unfold touchBarn
        have hb : W.isBarn s.idx = true := by
          cases hb : W.isBarn s.idx
          · have h0 : W.kind s.idx ≠ 0 := fun e => by simp [he e] at hh
            have h1 := isBarn_false hb
            simp [newKnock, hh, show W.kind s.idx % 2 = 1 by omega] at hnk
          · rfl
        have hcx : c.x = s.xb := by rw [h3, hw, hb]; rfl
        by_cases hc : s.cd = 0
        · simp only [hc, ite_true, hcx]
          by_cases hx : 48 ≤ s.xb
          · refine ⟨s.dx, by simp, ?_⟩
            have : (false || s.left == 1) = (s.left - 1 == 0) := by
              by_cases h1 : s.left = 1
              · simp [h1]
              · rw [Bool.false_or, beq_eq_false_iff_ne.2 h1, beq_eq_false_iff_ne.2 (by omega)]
            simp [h2, h8, h10, ← hvx, ht, hx, hl, hf]
            simpa using this
          · refine ⟨s.dx, by simp, ?_⟩
            simp [h2, h8, h10, ← hvx, ht, hx, ← hfl]
        · simp only [hc, ite_false]
          refine ⟨s.dx, by simp, ?_⟩
          simp [h2, h8, h10, ← hvx, ht, ← hfl]
    · simp only [ite_true]
      have hh : s.hit = true := by
        unfold newKnock at hnk; simp at hnk; exact hnk.1
      have hk := knockKind_eq W { s with kst := 255, fall := 70, tmr := 35, y := s.y } hw
        (.inr fun e => by simp [he e] at hh)
      refine ⟨if cKind (!W.isBarn s.idx) 255 c.x c.y = 2 then 255 else 1, by simp, ?_⟩
      unfold knocked
      simp only [knockY, show 128 ≤ 255 from by decide, ite_true]
      simp only at hk
      rw [hk, h2, h3, h9, h10, hfl]
  · have hct : c.tmr ≠ 0 := by omega
    rw [ite_eq_left (c := s.tmr ≠ 0) (by simpa using ht), ite_eq_left (c := c.tmr ≠ 0) (by simpa using hct)]
    have hy : knockY c.kst c.p c.y = knockY s.kst s.f s.y := by
      rw [h7, h1, h2]; unfold knockY; simp
    have hk := knockKind_eq W { s with tmr := s.tmr - 1, y := knockY s.kst s.f s.y } hw (.inl (hks ht))
    refine ⟨if cKind (!W.isBarn c.idx) c.kst c.x (knockY c.kst c.p c.y) = 2 then 255 else 1, by simp, ?_⟩
    unfold knocked
    simp only at hk ⊢
    rw [hk, hy, h3, h4, h6, h7, h8, h9, h10, hfl]

theorem scroll_eq (W : World) (s : State) (hw : s.wide = W.isBarn s.idx) :
    ∃ xb x0 wide idx hit, scroll W s = { s with xb := xb, x0 := x0, wide := wide, idx := idx, hit := hit } ∧
      wide = W.isBarn idx ∧
      (let n := ((if s.wide then s.xb else s.x0) + 256 - s.dx) % 256
       idx = (if 240 ≤ n then (s.idx + 1) % 64 else s.idx) ∧
       (if wide then xb else x0) = (if 240 ≤ n then (if W.isBarn ((s.idx + 1) % 64) then 183 else 159) else n) ∧
       hit = (!decide (240 ≤ n) && s.hit)) := by
  unfold scroll
  dsimp only
  generalize hn : ((if s.wide = true then s.xb else s.x0) + 256 - s.dx) % 256 = n
  by_cases h : 240 ≤ n
  · rw [ite_eq_left h]
    unfold spawn
    dsimp only
    by_cases hk : W.kind ((s.idx + 1) % 64) = 0 ∨ W.kind ((s.idx + 1) % 64) % 2 = 1
    · have hb : W.isBarn ((s.idx + 1) % 64) = false := by
        cases hb : W.isBarn ((s.idx + 1) % 64)
        · rfl
        · have := isBarn_true hb; omega
      rw [ite_eq_left hk]
      exact ⟨_, _, _, _, _, rfl, hb.symm, by simp [h, hb]⟩
    · have hb : W.isBarn ((s.idx + 1) % 64) = true := by
        cases hb : W.isBarn ((s.idx + 1) % 64)
        · exact absurd (isBarn_false hb) hk
        · rfl
      rw [ite_eq_right hk]
      exact ⟨_, _, _, _, _, rfl, hb.symm, by simp [h, hb]⟩
  · rw [ite_eq_right h]
    obtain ⟨f, on, over, fin, time, quiet, y, vy, vx, dx, dy, fx, fy, x0, xb, wide, idx, hit, tmr, kst, fall, cd,
      left, gf, gi, g1, g2, g3, dc, f1, f2, pa, wa⟩ := s
    cases wide
    · exact ⟨xb, n, false, idx, hit, rfl, hw, by simp [h]⟩
    · exact ⟨n, narrowX n, true, idx, hit, rfl, hw, by simp [h]⟩

theorem launch_eq (W : World) (s : State) (a : Bool) : ∃ gi gf, launch W s a = { s with gi := gi, gf := gf } := by
  unfold launch
  by_cases h : 32 ≤ s.vx
  · rw [ite_eq_left h]; exact ⟨_, _, rfl⟩
  · rw [ite_eq_right h]; exact ⟨_, _, rfl⟩

theorem draw_eq (W : World) (s : State) : ∃ dc f1 f2 q g1 g2 g3,
    draw W s = { s with
      hit := s.hit || contact W s, dc := dc, f1 := f1, f2 := f2, quiet := q, g1 := g1, g2 := g2, g3 := g3,
      y := if s.fall = 0 ∧ s.vx < 10 ∧ s.y < 125 then s.y + 1 else s.y, f := (s.f + 1) % 256 } := by
  unfold draw
  dsimp only
  by_cases h : s.f % 8 = 0
  · rw [ite_eq_left h]; exact ⟨_, _, _, _, _, _, _, rfl⟩
  · rw [ite_eq_right h]; exact ⟨_, _, _, _, _, _, _, rfl⟩

/-- A live game after the speeds, geese, animations and counters of a frame. -/
def pre (W : World) (s : State) (i : Input) : State :=
  let held := (i.up || s.tmr ≠ 0) || (i.down || s.tmr ≠ 0)
  let s := animate (moveGeese W { s with time := s.time + 1, vx := speedX s.f s.vx i.button, vy := speedY s.f s.vy held })
    i.button
  { s with fall := s.fall - 1, cd := s.cd - 1 }

theorem play_eq (W : World) (s : State) (i : Input) (h : Live W s) :
    play W s i = launch W (scroll W (moveY (moveX (geeseHits (buildings W (pre W s i) i.leftA))
      ((i.up || s.tmr ≠ 0) || (i.down || s.tmr ≠ 0))) (i.up || s.tmr ≠ 0) (i.down || s.tmr ≠ 0))) i.rightA := by
  unfold play pre
  dsimp only
  have ht : ¬ timeLimit ≤ s.time := by have := h.time; omega
  rw [ite_eq_right (c := s.fin = true) (by simp [h.fin]), ite_eq_right ht]
  rw [ite_eq_right (by show ¬ s.over = true; simp [h.over])]

theorem pre_reg (W : World) (s : State) (i : Input) : (pre W s i).reg = s.reg := by
  exact moveGeese_reg W { s with
    time := s.time + 1, vx := speedX s.f s.vx i.button, vy := speedY s.f s.vy ((i.up || s.tmr ≠ 0) || (i.down || s.tmr ≠ 0)) }

theorem geeseHits_eq (s : State) : ∃ g1 g2 g3,
    geeseHits s = { s with g1 := g1, g2 := g2, g3 := g3, vx := if s.reg then 16 else s.vx } := by
  unfold geeseHits
  dsimp only
  rw [gooseHit_reg, gooseHit_reg, gooseHit_reg]
  exact ⟨_, _, _, rfl⟩

theorem moveX_eq (s : State) (held : Bool) : moveX s held =
    { s with dx := if s.tmr = 0 then (gain s.vx held + s.fx) / 16 else s.dx,
             fx := if s.tmr = 0 then (gain s.vx held + s.fx) % 16 else s.fx } := by
  unfold moveX
  by_cases h : s.tmr = 0 <;> simp [h]

theorem moveY_eq (s : State) (up down : Bool) : moveY s up down =
    { s with dy := (s.vy + s.fy) / 16, fy := (s.vy + s.fy) % 16,
             y := if s.fin then s.y else cMoveY s.y ((s.vy + s.fy) / 16) up down } := by
  unfold moveY
  cases s.fin <;> simp [cMoveY]

theorem speedX_par (f vx : Nat) (b : Bool) : speedX (f % 2) vx b = speedX f vx b := by
  unfold speedX; simp only [Nat.mod_mod]

theorem speedY_par (f vy : Nat) (b : Bool) : speedY (f % 2) vy b = speedY f vy b := by
  unfold speedY; simp only [Nat.mod_mod]

/-- The state handed to `scroll`. -/
def moved (B : State) (g1 g2 g3 : Lane) (held up down : Bool) (r : Bool) (mx : Nat) : State :=
  { B with g1 := g1, g2 := g2, g3 := g3, vx := if r then 16 else B.vx, dx := mx,
           fx := if B.tmr = 0 then (gain (if r then 16 else B.vx) held + B.fx) % 16 else B.fx,
           dy := (B.vy + B.fy) / 16, fy := (B.vy + B.fy) % 16,
           y := if B.fin then B.y else cMoveY B.y ((B.vy + B.fy) / 16) up down }

/-- The stages after the contact with buildings. -/
theorem post_eq (W : World) (S : State) (b : Bump) (dx : Nat) (held up down ra : Bool)
    (hdx : b.tmr ≠ 0 → dx = b.mv.getD 0) (hw : S.wide = W.isBarn S.idx) :
    let B := bumped S b dx
    let P := launch W (scroll W (moveY (moveX (geeseHits B) held) up down)) ra
    let vx := if S.reg then 16 else b.vx
    let e := gain vx held + S.fx
    let mx := if b.tmr = 0 then e / 16 else b.mv.getD 0
    let y := if b.left = 0 then b.y else cMoveY b.y ((S.vy + S.fy) / 16) up down
    let n := ((if S.wide then S.xb else S.x0) + 256 - mx) % 256
    let idx := if 240 ≤ n then (S.idx + 1) % 64 else S.idx
    let d : Core :=
      { p := S.f % 2, y := y, vy := S.vy, vx := vx, fx := if b.tmr = 0 then e % 16 else S.fx, fy := (S.vy + S.fy) % 16,
        x := if 240 ≤ n then (if W.isBarn ((S.idx + 1) % 64) then 183 else 159) else n,
        idx := idx, hit := !decide (240 ≤ n) && b.hit, tmr := b.tmr, kst := b.kst, fall := b.fall, cd := b.cd,
        left := b.left }
    core P = d ∧ P.wide = W.isBarn P.idx ∧ P.dx = mx := by
  intro B
  obtain ⟨g1, g2, g3, hg⟩ := geeseHits_eq B
  have hr : B.reg = S.reg := rfl
  rw [hr] at hg
  rw [hg, moveX_eq, moveY_eq]
  dsimp only
  have hmx : (if B.tmr = 0 then (gain (if S.reg then 16 else B.vx) held + B.fx) / 16 else B.dx) =
      (if b.tmr = 0 then (gain (if S.reg then 16 else b.vx) held + S.fx) / 16 else b.mv.getD 0) := by
    show (if b.tmr = 0 then (gain (if S.reg then 16 else b.vx) held + S.fx) / 16 else dx) = _
    by_cases ht : b.tmr = 0
    · simp only [ht, ite_true]
    · simp only [ht, ite_false]; exact hdx ht
  rw [hmx]
  generalize (if b.tmr = 0 then (gain (if S.reg then 16 else b.vx) held + S.fx) / 16 else b.mv.getD 0) = mx
  obtain ⟨xb, x0, wide, idx, hit, hs, h1, h2, h3, h4⟩ := scroll_eq W (moved B g1 g2 g3 held up down S.reg mx) hw
  obtain ⟨gi, gf, hl⟩ := launch_eq W (scroll W (moved B g1 g2 g3 held up down S.reg mx)) ra
  change core (launch W (scroll W (moved B g1 g2 g3 held up down S.reg mx)) ra) = _ ∧
    (launch W (scroll W (moved B g1 g2 g3 held up down S.reg mx)) ra).wide =
      W.isBarn (launch W (scroll W (moved B g1 g2 g3 held up down S.reg mx)) ra).idx ∧
    (launch W (scroll W (moved B g1 g2 g3 held up down S.reg mx)) ra).dx = mx
  rw [hl, hs]
  refine ⟨?_, h1, rfl⟩
  simp only [core]
  have hfin : (moved B g1 g2 g3 held up down S.reg mx).y =
      (if b.left = 0 then b.y else cMoveY b.y ((S.vy + S.fy) / 16) up down) := by
    show (if (b.left == 0) = true then b.y else _) = _
    simp only [beq_iff_eq]; rfl
  rw [hfin, h2, h3, h4]
  rfl

theorem core_play (W : World) (s : State) (i : Input) (h : Live W s) :
    core (draw W (play W s i)) =
      cstep W.isBarn (core s) i.pad s.reg (W.touch (play W s i).pa (play W s i).wa) := by
  have hb := buildings_eq W (pre W s i) i.leftA (core s) (speedX s.f s.vx i.button) h.fin h.left h.wide h.kst h.empty
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨dx, hdx, hb⟩ := hb
  have hp := post_eq W (pre W s i) _ dx ((i.up || s.tmr ≠ 0) || (i.down || s.tmr ≠ 0)) (i.up || s.tmr ≠ 0)
    (i.down || s.tmr ≠ 0) i.rightA hdx h.wide
  dsimp only at hp
  rw [← hb, ← play_eq W s i h, pre_reg] at hp
  obtain ⟨hc, hwide, -⟩ := hp
  obtain ⟨dc, f1, f2, q, g1, g2, g3, hd⟩ := draw_eq W (play W s i)
  rw [hd, contact_eq W _ hwide]
  generalize W.touch (play W s i).pa (play W s i).wa = k
  generalize play W s i = P at hc hwide
  have hP : core { P with hit := P.hit || k (core P), dc := dc, f1 := f1, f2 := f2, quiet := q, g1 := g1, g2 := g2, g3 := g3, y := if P.fall = 0 ∧ P.vx < 10 ∧ P.y < 125 then P.y + 1 else P.y, f := (P.f + 1) % 256 } =
      { core P with hit := (core P).hit || k (core P), p := 1 - (core P).p, y := if (core P).fall = 0 ∧ (core P).vx < 10 ∧ (core P).y < 125 then (core P).y + 1 else (core P).y } := by
    simp only [core, Core.mk.injEq, and_true]
    exact ⟨by omega, rfl⟩
  rw [hP, hc]
  unfold cstep
  dsimp only
  have e1 : speedX (core s).p (core s).vx i.pad.button = speedX s.f s.vx i.button := speedX_par ..
  have e2 : ∀ b, speedY (core s).p (core s).vy b = speedY s.f s.vy b := fun b => speedY_par ..
  unfold cMove cY cN cDx cE cVx cBump cVy cHeld cUp cDown
  rw [e1, e2]
  rfl

end Barn
