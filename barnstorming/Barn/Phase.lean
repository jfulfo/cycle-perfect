import Barn.Step
/-!
# Why ten barns take 911 frames

The proof follows the plane through a small number of phases.  Each phase carries one inequality of the form
"`911 ≤ t +` (what is still to be done at least)".  Heights matter only once: on the way from the windmill down to the
first barn.  `r = 0` gives the bound for the tenth barn (frame 911), `r = 1` the one for the ninth (frame 828).
-/
namespace Barn
set_option maxHeartbeats 2000000

/-! ### Arithmetic of the approach and of one loop -/

/-- Fastest useful speed in frame `t` of the approach: a faster plane arrives too fast to be knocked back. -/
def top (t : Nat) : Nat := min (t / 2) (min 37 (114 - t / 2))

/-- Sixteenths of a pixel covered at that speed. -/
def dist : Nat → Nat
  | 0 => 0
  | t + 1 => dist t + top (t + 1)

/-- Sixteenths covered in `m` frames of flight from rest after a knock; `p`: parity of the frame of the last touch. -/
def prog (p : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => prog p m + (p + m + 1) / 2

theorem dist_facts : ∀ t < 163, dist t ≤ 4609 ∧ (2000 ≤ dist t → dist t + 1369 ≤ 37 * t ∧ 74 ≤ t) ∧
    (2110 ≤ dist t → 95 ≤ t) ∧ (156 ≤ t + 1 → dist t + 1369 ≤ 37 * t) := by decide +kernel

/-- `z = 1` in the one favourable case: last touch on an odd frame, no fraction lost. -/
def lucky (p u : Nat) : Nat := if p = 1 ∧ u = 0 then 1 else 0

def LoopAt (p u m : Nat) : Prop := u + 897 + 560 ≤ prog p m + 928 →
    46 ≤ m + lucky p u ∧
    ((p + m) % 2 = 0 → 47 ≤ m + lucky p u ∨ prog p m + 897 + (p + m) / 2 < u + 897 + 560)

instance (p u m : Nat) : Decidable (LoopAt p u m) := by unfold LoopAt; infer_instance

theorem loop_facts : ∀ p < 2, ∀ u < 48, ∀ m < 60, LoopAt p u m := by decide +kernel

/-! ### What a frame does at a barn and at anything else, without Booleans -/

/-- Speed after reading the button. -/
def Steer (c : Core) (v : Nat) : Prop :=
  v ≤ 37 ∧ v ≤ c.vx + (1 - c.p) ∧ c.vx ≤ v + (1 - c.p) ∧ (c.vx < 24 → v = c.vx + (1 - c.p))

theorem steer {c : Core} (hp : c.p < 2) (hv : c.vx ≤ 37) (b : Bool) : Steer c (speedX c.p c.vx b) := by
  have := speedX_bounds c.p c.vx b hv
  unfold Steer
  rw [Nat.mod_eq_of_lt hp] at this; exact this

/-- A knock that goes on. -/
def Going (c : Core) (b : Bump) : Prop :=
  c.tmr ≠ 0 ∧ b.tmr = c.tmr - 1 ∧ b.kst = c.kst ∧ b.cd = c.cd - 1 ∧ b.left = c.left ∧
  ((c.kst = 2 ∧ b.vx = 0) ∨ (c.kst ≤ 1 ∧ b.vx = 4))

theorem barn_bump {barn : Nat → Bool} {c : Core} {i : Pad} {b : Bump} (h : WF barn c) (hb : barn c.idx = true)
    (B : BumpFacts barn c i b) :
    Going c b ∨
    (c.tmr = 0 ∧ 12 ≤ c.x ∧ c.x ≤ 59 ∧ c.y < 121 ∧ b.tmr = 35 ∧ b.cd = c.cd - 1 ∧ b.left = c.left ∧
      ((b.kst = 2 ∧ 57 ≤ c.x ∧ b.vx = 0) ∨ (b.kst ≤ 1 ∧ c.x ≤ 56 ∧ b.vx = 4))) ∨
    (c.tmr = 0 ∧ c.x ≤ 58 ∧ c.cd ≤ 1 ∧ (c.x < 12 ∨ 100 ≤ c.y) ∧ b.tmr = 0 ∧ b.cd = 80 ∧
      ((48 ≤ c.x ∧ b.left = c.left - 1) ∨ (c.x < 48 ∧ b.left = c.left)) ∧ Steer c b.vx) ∨
    (c.tmr = 0 ∧ b.tmr = 0 ∧ b.cd = c.cd - 1 ∧ b.left = c.left ∧ Steer c b.vx) := by
  have hk := h.kst
  rcases B with ⟨h1, h2, h3, _, h5, h6, _, h8, h9, _⟩ | ⟨h1, hh, h2, h3, h4, _, h6, _, h7, h8, _, h9, h10, _⟩ |
    ⟨h1, hh, h2, _, h4, h5, _, _, h7, h8, h9, _, h10, _⟩ | ⟨h1, _, h2, _, _, h5, h6, _, h7, _⟩
  · refine .inl ⟨h1, h2, h3, h5, h6, ?_⟩
    by_cases e : c.kst = 2
    · exact .inl ⟨e, h8 e⟩
    · exact .inr ⟨by have := hk h1; omega, h9 e⟩
  · have hx := (h.hit hh).1
    have h6 := h6 hb
    have h4 := h4 hb
    have hl : barnLimit i.leftA ≤ 121 := by unfold barnLimit; split <;> omega
    refine .inr (.inl ⟨h1, h6.1, hx, by omega, h2, h7, h8, ?_⟩)
    by_cases e : b.kst = 2
    · exact .inl ⟨e, h4.1 e, h9 e⟩
    · exact .inr ⟨by omega, by have := mt h4.2 e; omega, h10 e⟩
  · have hx := h.hit hh
    have hl : 100 ≤ barnLimit i.leftA := by unfold barnLimit; split <;> omega
    refine .inr (.inr (.inl ⟨h1, ?_, h2, by omega, h5, h7, ?_, by rw [h10]; exact steer h.p h.vx _⟩))
    · rcases h4 with e | e
      · omega
      · exact hx.2 hb (by omega)
    · by_cases e : 48 ≤ c.x
      · exact .inl ⟨e, h8 e⟩
      · exact .inr ⟨by omega, h9 (by omega)⟩
  · exact .inr (.inr (.inr ⟨h1, h2, h5, h6, by rw [h7]; exact steer h.p h.vx _⟩))

theorem mill_bump {barn : Nat → Bool} {c : Core} {i : Pad} {b : Bump} (h : WF barn c) (hb : barn c.idx = false)
    (B : BumpFacts barn c i b) :
    Going c b ∨
    (c.tmr = 0 ∧ 9 ≤ c.x ∧ c.x ≤ 35 ∧ b.tmr = 35 ∧ b.cd = c.cd - 1 ∧ b.left = c.left ∧
      ((b.kst = 2 ∧ b.vx = 0) ∨ (b.kst ≤ 1 ∧ b.vx = 4))) ∨
    (c.tmr = 0 ∧ c.hit = false ∧ b.tmr = 0 ∧ b.cd = c.cd - 1 ∧ b.left = c.left ∧ Steer c b.vx) := by
  have hk := h.kst
  rcases B with ⟨h1, h2, h3, _, h5, h6, _, h8, h9, _⟩ | ⟨h1, hh, h2, h3, _, h4, h6, _, h7, h8, _, h9, h10, _⟩ |
    ⟨h1, hh, h2, hbb, _⟩ | ⟨h1, hh, h2, _, _, h5, h6, _, h7, _⟩
  · refine .inl ⟨h1, h2, h3, h5, h6, ?_⟩
    by_cases e : c.kst = 2
    · exact .inl ⟨e, h8 e⟩
    · exact .inr ⟨by have := hk h1; omega, h9 e⟩
  · have hx := h.hmill hh hb
    refine .inr (.inl ⟨h1, hx.1, hx.2.1, h2, h7, h8, ?_⟩)
    by_cases e : b.kst = 2
    · exact .inl ⟨e, h9 e⟩
    · exact .inr ⟨by omega, h10 e⟩
  · rw [hb] at hbb; cases hbb
  · refine .inr (.inr ⟨h1, ?_, h2, h5, h6, by rw [h7]; exact steer h.p h.vx _⟩)
    cases e : c.hit
    · rfl
    · have := (hh e).2.1; rw [hb] at this; cases this

/-! ### The phases -/

/-- The loop bound for a plane that is knocked back right after frame `s`, at `16 x - fx = u + 897`. -/
def Pay (left s u : Nat) : Prop := 911 ≤ s + 83 * left ∧ (s % 2 = 1 → u = 0 → 912 ≤ s + 83 * left)

/-- Where the plane can be after frame `t`.  `LB a`: the geese, `a` frames into a backward knock.  `LF`: no goose is near. -/
inductive Phase (r t : Nat) (c : Core) (dx : Nat) (LB : Nat → Prop) (LF : Prop) : Prop
  /-- before the first object -/
  | start (ht : t ≤ 162) (left : c.left = 10) (tmr : c.tmr = 0) (idx : c.idx = 0) (x : c.x = 0)
      (v1 : c.vx ≤ top t) (v2 : min 16 (t / 2) ≤ c.vx) (far : c.fx ≤ dist t)
  /-- at the first windmill -/
  | mill (ht : t ≤ 162) (left : c.left = 10) (tmr : c.tmr = 0) (idx : c.idx = 1)
      (v1 : c.vx ≤ top t) (v2 : min 16 (t / 2) ≤ c.vx) (far : 2560 + c.fx ≤ dist t + 16 * c.x)
      (low : c.hit = false → c.x ≤ 27 → 2560 + c.fx + c.y ≤ dist t + 58 + 16 * c.x)
  /-- coming down to the first barn: each two pixels of height cost a frame of flying slower -/
  | down (ht : t ≤ 162) (left : c.left = 10) (tmr : c.tmr = 0) (idx : c.idx = 2) (x : 48 ≤ c.x)
      (v1 : c.vx ≤ top t) (v2 : 16 ≤ c.vx) (far0 : 5504 + c.fx ≤ dist t + 16 * c.x)
      (far : 5504 + c.fx + c.y ≤ dist t + 58 + 16 * c.x)
  /-- too fast to be knocked back at the barn, or hit by a goose so late that the plane is too high -/
  | rush (ht : t ≤ 162) (ht2 : 156 ≤ t) (left : c.left = 10) (tmr : c.tmr = 0) (v2 : 16 ≤ c.vx)
      (far : (c.idx = 0 ∧ c.x = 0) ∨ (c.idx = 1 ∧ 2560 + c.fx + 1369 ≤ 37 * t + 16 * c.x) ∨
        (c.idx = 2 ∧ 48 ≤ c.x ∧ 5504 + c.fx + 1369 ≤ 37 * t + 16 * c.x))
      (why : 115 ≤ c.vx + t / 2 ∨ c.y ≤ 66 + 2 * (t - 156))
  /-- later than frame 162, or so far away that it will be -/
  | late (left : c.left = 10)
      (far : (163 ≤ t ∧ c.idx ≤ 2) ∨ (c.idx = 1 ∧ 3979 + c.fx ≤ 37 * t + 21 * c.tmr + 16 * c.x) ∨
        (c.idx = 2 ∧ 6923 + c.fx ≤ 37 * t + 21 * c.tmr + 16 * c.x))
      (x0 : c.idx = 0 → c.x = 0 ∧ c.tmr = 0)
      (x : c.idx = 2 → 59 ≤ c.x)
      (v0 : c.tmr = 0 → c.idx = 2 → 16 ≤ c.vx ∨ 60 + 2 * (16 - c.vx) + c.p ≤ c.x + 1)
      (v1 : c.tmr ≠ 0 → c.idx = 2 → c.kst ≤ 1 ∧ 110 + c.tmr ≤ c.x)
  /-- in front of the first barn, close enough to touch it -/
  | near (left : r < c.left) (left10 : c.left ≤ 10) (tmr : c.tmr = 0) (idx : c.idx = 2) (x : 48 ≤ c.x) (x2 : c.x ≤ 58) (v : 16 ≤ c.vx)
      (pay : 911 + 83 ≤ t + 1 + 83 * c.left)
      (even : t % 2 = 0 → 911 + 83 ≤ t + 83 * c.left ∨ c.x ≤ 56 ∨ 897 + c.vx + c.fx < 16 * c.x)
      (later : c.left < 10 → c.cd = 0 ∧ (17 ≤ c.vx ∨ c.y ≤ 68 + 2 * (1 - c.p)))
  /-- a barn has just been counted; the plane can still be knocked back -/
  | wait (left : r < c.left) (left10 : c.left ≤ 10) (tmr : c.tmr = 0) (idx : c.idx = 2) (x : 57 ≤ c.x) (x2 : c.x ≤ 58) (v : 16 ≤ c.vx)
      (cd : 16 * c.x + 3 ≤ 15 * c.cd + c.fx) (u : Nat) (hu : 16 * c.x = u + 897 + c.fx) (pay : Pay c.left t u)
  /-- being knocked back -/
  | back (left : r < c.left) (left10 : c.left ≤ 10) (s a u : Nat) (ht : t = s + a) (a1 : 1 ≤ a) (a2 : a ≤ 35) (tmr : c.tmr + a = 36)
      (kst : c.kst = 2) (idx : c.idx = 2) (hdx : dx = 255) (lanes : LB a) (hu : u < 48)
      (x : 16 * c.x = u + 897 + c.fx + 16 * a) (pay : Pay c.left s u) (cda : c.cd + a ≤ 80)
  /-- flying back to the barn from rest -/
  | fly (left : r < c.left) (left10 : c.left ≤ 10) (s m u : Nat) (ht : t = s + 36 + m) (tmr : c.tmr = 0) (idx : c.idx = 2) (x0 : 59 ≤ c.x)
      (hu : u < 48) (v1 : c.vx ≤ (s % 2 + m) / 2) (v2 : min 16 ((s % 2 + m) / 2) ≤ c.vx)
      (x : u + 897 + 560 + c.fx ≤ 16 * c.x + prog (s % 2) m) (pay : Pay c.left s u)
      (lanes : (s % 2 + m) / 2 ≤ 15 → LF ∧ dx ≤ 1) (cdm : c.cd + 36 + m ≤ 80 ∨ c.cd = 0)
      (v3 : min 17 ((s % 2 + m) / 2) ≤ c.vx ∨ c.y ≤ 68 + 2 * (1 - c.p))
  /-- past the first barn; nothing can be counted before the next one, number 4 -/
  | past (left : r < c.left) (left10 : c.left ≤ 10)
      (far : (c.idx = 2 ∧ ((c.tmr = 0 ∧ (c.x ≤ 47 ∨ (16 ≤ c.vx ∧ c.x ≤ 56 ∧ 16 * c.x ≤ 15 * c.cd + 602 + c.fx))) ∨
            (c.tmr ≠ 0 ∧ c.kst ≤ 1 ∧ c.x ≤ 21 + c.tmr)) ∧
          37370 + c.fx ≤ 37 * t + 2960 * c.left + 16 * c.x + 4544) ∨
        (c.idx = 3 ∧ 37370 + c.fx ≤ 37 * t + 2960 * c.left + 16 * c.x + 1984) ∨
        (c.idx = 4 ∧ 60 ≤ c.x ∧ 37370 + c.fx + 944 ≤ 37 * t + 2960 * c.left + 16 * c.x))
  /-- anywhere: between two counts there are 80 frames -/
  | far (left : r < c.left) (left10 : c.left ≤ 10) (pay : 931 + 80 ≤ t + 80 * c.left + max 1 c.cd)

/-- What the geese do, as far as the phases need it. -/
structure GeeseOK (t : Nat) (c d : Core) (g : Bool) (dx : Nat) (LB : Nat → Prop) (LF : Prop) (LB' : Nat → Prop) (LF' : Prop) : Prop where
  low : g = true → c.y ≤ 66
  early : t < 32 → g = false
  quiet1 : LB 35 → g = false
  quiet2 : LF → g = false
  back1 : d.vx < 32 → LB' 1
  back : ∀ a, 1 ≤ a → a < 35 → dx = 255 → d.vx < 32 → LB a → LB' (a + 1)
  far1 : dx = 255 → d.vx < 32 → LB 35 → LF'
  far : dx ≤ 1 → d.vx < 32 → LF → LF'

structure Map (barn : Nat → Bool) : Prop where
  b0 : barn 0 = false
  b1 : barn 1 = false
  b2 : barn 2 = true
  b3 : barn 3 = false
  b4 : barn 4 = true

def Next (r t : Nat) (d : Core) (dx : Nat) (LB : Nat → Prop) (LF : Prop) : Prop :=
  (d.left ≤ r ∧ 911 ≤ t + 1 + 83 * r) ∨ Phase r (t + 1) d dx LB LF

section
variable {barn : Nat → Bool} {c d : Core} {i : Pad} {g : Bool} {b : Bump} {dx dx' : Nat} {r t : Nat}
  {LB LB' : Nat → Prop} {LF LF' : Prop}

theorem next_far (hr : r ≤ 1) (F : Frame barn c i g d b dx') (hw : WF barn c)
    (left : r < c.left) (left10 : c.left ≤ 10) (pay : 931 + 80 ≤ t + 80 * c.left + max 1 c.cd) :
    Next r t d dx' LB' LF' := by
  have h1 := F.cd; have h2 := F.left
  have key : (b.cd = c.cd - 1 ∧ b.left = c.left) ∨ (c.cd ≤ 1 ∧ b.cd = 80 ∧ (b.left = c.left ∨ b.left = c.left - 1)) := by
    cases hb : barn c.idx
    · rcases mill_bump hw hb F.bump with h | h | h
      · exact .inl ⟨h.2.2.2.1, h.2.2.2.2.1⟩
      · exact .inl ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩
      · exact .inl ⟨h.2.2.2.1, h.2.2.2.2.1⟩
    · rcases barn_bump hw hb F.bump with h | h | h | h
      · exact .inl ⟨h.2.2.2.1, h.2.2.2.2.1⟩
      · exact .inl ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
      · exact .inr ⟨h.2.2.1, h.2.2.2.2.2.1, by omega⟩
      · exact .inl ⟨h.2.2.1, h.2.2.2.1⟩
  by_cases hd : d.left ≤ r
  · left; omega
  · right; exact .far (by omega) (by omega) (by omega)

/-- Past the first barn. -/
theorem next_past (hr : r ≤ 1) (M : Map barn) (F : Frame barn c i g d b dx') (hw : WF barn c)
    (left : r < c.left) (left10 : c.left ≤ 10)
    (far : (c.idx = 2 ∧ ((c.tmr = 0 ∧ (c.x ≤ 47 ∨ (16 ≤ c.vx ∧ c.x ≤ 56 ∧ 16 * c.x ≤ 15 * c.cd + 602 + c.fx))) ∨
            (c.tmr ≠ 0 ∧ c.kst ≤ 1 ∧ c.x ≤ 21 + c.tmr)) ∧
          37370 + c.fx ≤ 37 * t + 2960 * c.left + 16 * c.x + 4544) ∨
        (c.idx = 3 ∧ 37370 + c.fx ≤ 37 * t + 2960 * c.left + 16 * c.x + 1984) ∨
        (c.idx = 4 ∧ 60 ≤ c.x ∧ 37370 + c.fx + 944 ≤ 37 * t + 2960 * c.left + 16 * c.x)) :
    Next r t d dx' LB' LF' := by
  obtain ⟨hB, -, ftmr, fkst, fcd, fleft, fvx, ftr, -⟩ := F
  have hfx := hw.fx; have hx := hw.x
  have hv : d.vx = 16 ∨ d.vx = b.vx := by rcases fvx with h | h; exact .inl h.2; exact .inr h.2
  clear fvx
  right
  -- the new position is in the same list, or the next barn has been reached
  have goal : ∀ (_ : d.left = c.left),
      ((d.idx = 2 ∧ ((d.tmr = 0 ∧ (d.x ≤ 47 ∨ (16 ≤ d.vx ∧ d.x ≤ 56 ∧ 16 * d.x ≤ 15 * d.cd + 602 + d.fx))) ∨
            (d.tmr ≠ 0 ∧ d.kst ≤ 1 ∧ d.x ≤ 21 + d.tmr)) ∧
          37370 + d.fx ≤ 37 * (t + 1) + 2960 * d.left + 16 * d.x + 4544) ∨
        (d.idx = 3 ∧ 37370 + d.fx ≤ 37 * (t + 1) + 2960 * d.left + 16 * d.x + 1984) ∨
        (d.idx = 4 ∧ 37370 + d.fx + 944 ≤ 37 * (t + 1) + 2960 * d.left + 16 * d.x)) →
      Phase r (t + 1) d dx' LB' LF' := by
    intro hl h
    by_cases h60 : d.idx = 4 ∧ d.x < 60
    · exact .far (by omega) (by omega) (by omega)
    · exact .past (by omega) (by omega) (by omega)
  rcases far with ⟨hi, hs, hp⟩ | ⟨hi, hp⟩ | ⟨hi, h60, hp⟩
  · have hb : barn c.idx = true := by rw [hi]; exact M.b2
    have e3 : (if barn ((c.idx + 1) % 64) then 183 else 159) = 159 := by rw [hi]; simp [M.b3]
    have hB := barn_bump hw hb hB
    have hl : b.left = c.left := by unfold Going at hB; omega
    have hvb : b.vx ≤ 37 := by unfold Going Steer at hB; omega
    refine goal (by omega) ?_
    -- the state at the first barn, whatever happens there
    have hs' : (b.tmr ≠ 0 ∧ b.kst ≤ 1 ∧ c.x ≤ 22 + b.tmr ∧ b.vx = 4) ∨ (b.tmr = 0 ∧ c.x ≤ 47) ∨
        (b.tmr = 0 ∧ 16 ≤ b.vx ∧ c.x ≤ 56 ∧ b.cd + 1 = c.cd ∧ 16 * c.x ≤ 15 * c.cd + 602 + c.fx) := by
      unfold Going Steer at hB
      rcases hB with hB | hB | hB | hB <;> omega
    clear hB hs
    rcases ftr with ⟨n, tr1, tr2, tr3, tr4, tr5, sh, _⟩ | ⟨tr1, tr2, tr3, tr4, tr5, tr6⟩ | ⟨tr1, tr2, tr3, tr4, sh⟩
    · unfold Shift at sh; rw [e3] at sh
      rcases sh with sh | sh
      · left
        refine ⟨by omega, .inl ⟨tr1, ?_⟩, by (first | (clear e3 tr4 goal hs'; omega) | omega)⟩
        rcases hs' with h | h | h
        · (first | (clear hv goal e3 tr4 sh; omega) | omega)
        · left; omega
        · right; (first | (clear e3 goal; omega) | omega)
      · right; left; (first | (clear e3 tr4 goal hs'; omega) | omega)
    · omega
    · unfold Shift at sh; rw [e3] at sh
      rcases sh with sh | sh
      · left; exact ⟨by omega, .inr ⟨tr1, by omega, by omega⟩, by omega⟩
      · right; left; omega
  · have hb : barn c.idx = false := by rw [hi]; exact M.b3
    have e3 : (if barn ((c.idx + 1) % 64) then 183 else 159) = 183 := by rw [hi]; simp [M.b4]
    have hB := mill_bump hw hb hB
    have hl : b.left = c.left := by unfold Going at hB; omega
    have hvb : b.vx ≤ 37 := by unfold Going Steer at hB; omega
    clear hB
    refine goal (by omega) ?_
    rcases ftr with ⟨n, tr1, tr2, tr3, tr4, tr5, sh, _⟩ | ⟨tr1, tr2, tr3, tr4, tr5, tr6⟩ | ⟨tr1, tr2, tr3, tr4, sh⟩
    · unfold Shift at sh; rw [e3] at sh
      rcases sh with sh | sh
      · right; left; (first | (clear e3 tr4 goal; omega) | omega)
      · right; right; (first | (clear e3 goal tr4; omega) | omega)
    · right; left; omega
    · unfold Shift at sh; rw [e3] at sh
      rcases sh with sh | sh
      · right; left; omega
      · right; right; omega
  · have hb : barn c.idx = true := by rw [hi]; exact M.b4
    have hB := barn_bump hw hb hB
    have hl : b.left = c.left := by unfold Going at hB; omega
    have hvb : b.vx ≤ 37 := by unfold Going Steer at hB; omega
    clear hB
    refine goal (by omega) ?_
    right; right
    rcases ftr with ⟨n, tr1, tr2, tr3, tr4, tr5, sh, _⟩ | ⟨tr1, tr2, tr3, tr4, tr5, tr6⟩ | ⟨tr1, tr2, tr3, tr4, sh⟩
    · unfold Shift at sh; rcases sh with sh | sh <;> (first | (clear tr4 goal; omega) | omega)
    · omega
    · unfold Shift at sh; rcases sh with sh | sh <;> omega
end
end Barn
