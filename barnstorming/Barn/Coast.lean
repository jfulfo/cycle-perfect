import Barn.Phase
/-!
# After the last input

With no key pressed the height only changes through knocks.  `Safe L c`: with the height limit `L` of the switch, no
barn will ever be counted again.  `Pre c`: at most one more, because behind every barn up to number 17 stands a windmill
that knocks a low plane up until it is above all barns' limits.
-/
namespace Barn
set_option maxHeartbeats 4000000

/-- The plane will not sink by itself. -/
def NoSink (c : Core) : Prop := 10 ≤ c.vx ∨ 31 + c.p ≤ c.fall + 2 * c.vx

/-- A windmill that fills the columns 32 and 33 from height 62 down. -/
def Solid (k : Core → Bool) (n : Nat) : Prop :=
  ∀ d : Core, d.idx = n → 62 ≤ d.y → d.y ≤ 125 → 32 ≤ d.x → d.x ≤ 33 → k d = true

structure More (barn : Nat → Bool) (c : Core) (i : Pad) (k : Core → Bool) (d : Core) (b : Bump) : Prop where
  fall : d.fall = b.fall
  knocked : c.tmr ≠ 0 → d.y = min 125 (max 20 (knockY c.kst c.p c.y))
  flying : c.tmr = 0 → NoSink d → d.y ≤ c.y + 2 ∧ c.y ≤ d.y + 2 ∧ (i.up = false → i.down = false → d.y = c.y)
  kind1 : c.tmr = 0 → d.tmr ≠ 0 → d.kst = 1 → barn c.idx = true ∧ 90 ≤ c.y
  solid : d.hit = false → NoSink d → Solid k d.idx → 32 ≤ d.x → d.x ≤ 33 → d.y ≤ 61
  edge : (∀ e : Core, k e = true → barn e.idx = true → e.x = 58 → e.y ≤ 117) →
    d.hit = true → barn d.idx = true → d.x = 58 → d.cd = 0 → NoSink d → d.y ≤ 117
  sink : NoSink c → NoSink d

theorem step_more (barn : Nat → Bool) (c : Core) (i : Pad) (g : Bool) (k : Core → Bool)
    (h : WF barn c) (hl : c.left ≠ 0) :
    More barn c i k (cstep barn c i g k) (cBump barn c i) := by
  have hB := bump_facts barn c i h
  have hM := move_cases barn c i g h
  have hV := vx_facts barn c i g
  have hs := speedX_bounds c.p c.vx i.button h.vx
  have hVY := speedY_mem c.p c.vy (cHeld c i) h.vy
  have hfy := h.fy
  have hy1 := h.ylo
  have hy2 := h.yhi
  have hp := h.p
  have hyeq : (cstep barn c i g k).y =
      if (cBump barn c i).fall = 0 ∧ cVx barn c i g < 10 ∧ cY barn c i < 125 then cY barn c i + 1 else cY barn c i := rfl
  have hns : NoSink (cstep barn c i g k) → (cstep barn c i g k).y = cY barn c i := by
    intro hn
    have hn : 10 ≤ cVx barn c i g ∨ 31 + (1 - c.p) ≤ (cBump barn c i).fall + 2 * cVx barn c i g := hn
    rw [hyeq, ite_eq_right (by omega)]
  have hdy : (cVy c i + c.fy) / 16 ≤ 2 := by
    show (speedY c.p c.vy (cHeld c i) + c.fy) / 16 ≤ 2; omega
  have hhit : (cstep barn c i g k).hit = ((cMove barn c i g).hit || k (cMove barn c i g)) := rfl
  have hcy := step_y barn c i h hl
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ht
    have hby : (cBump barn c i).y = knockY c.kst c.p c.y ∧ (cBump barn c i).fall = c.fall - 1 ∧
        (cBump barn c i).left = c.left := by
      rcases hB with ⟨_, _, _, h3, _, h2, _, _, _, h1⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact ⟨h1, h3, h2⟩
      all_goals exact absurd h1 ht
    have hf := h.fall ht
    rw [hyeq, ite_eq_right (by omega)]
    unfold cY
    rw [hby.2.2, ite_eq_right hl, hby.1]
    have hk : knockY c.kst c.p c.y < 200 := by unfold knockY; dsimp only; (repeat' split) <;> omega
    have hu : cUp c i = true := by unfold cUp; simp [ht]
    have hd : cDown c i = true := by unfold cDown; simp [ht]
    rw [hu, hd]
    unfold cMoveY; simp only [ite_true]
    congr 2; omega
  · intro ht hn
    rw [hns hn]
    have hby : (cBump barn c i).y = c.y := by
      cases hB
      · exact absurd ht (by assumption)
      · assumption
      · assumption
      · assumption
    unfold cY
    rw [hby]
    split
    · exact ⟨by omega, by omega, fun _ _ => rfl⟩
    · have hu : cUp c i = i.up := by unfold cUp; simp [ht]
      have hd : cDown c i = i.down := by unfold cDown; simp [ht]
      rw [hu, hd]
      unfold cMoveY; dsimp only
      cases i.up <;> cases i.down <;> simp <;> omega
  · intro ht ht2 h1
    have ht2 : (cBump barn c i).tmr ≠ 0 := ht2
    have h1 : (cBump barn c i).kst = 1 := h1
    unfold cBump at ht2 h1
    rcases bump_cases (!barn c.idx) c (speedX c.p c.vx i.button) i.leftA with ⟨a, _⟩ | ⟨_, _, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, _, e⟩
    · exact absurd ht a
    · rw [e] at h1
      have h1 : cKind (!barn c.idx) 255 c.x c.y = 1 := h1
      unfold cKind at h1
      cases hb : barn c.idx
      · rw [hb] at h1; simp at h1; split at h1 <;> omega
      · rw [hb] at h1; simp at h1
        refine ⟨rfl, ?_⟩
        split at h1
        · omega
        · split at h1 <;> omega
    · rw [e] at ht2; exact absurd rfl ht2
    · rw [e] at ht2; exact absurd rfl ht2
  · intro hh hn hsol h1 h2
    rw [hhit, Bool.or_eq_false_iff] at hh
    rw [hns hn]
    by_cases h62 : 62 ≤ cY barn c i
    · have := hsol (cMove barn c i g) rfl h62 hcy.2 h1 h2
      rw [hh.2] at this; cases this
    · omega
  · intro hk hh hb hx hcd hn
    rw [hns hn]
    rw [hhit, Bool.or_eq_true] at hh
    rcases hh with hh | hh
    · exfalso
      have hcd : (cBump barn c i).cd = 0 := hcd
      have hb : (cBump barn c i).hit = true := by
        rcases hM with ⟨_, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, _, _, _, e⟩
        · rw [← e]; exact hh
        · rw [e] at hh; cases hh
        · rw [← e]; exact hh
      rcases hB with ⟨_, _, _, _, _, _, e, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, e, _⟩ | ⟨_, _, _, _, _, _, _, _, e, _⟩ |
        ⟨_, h4, _, _, _, e2, _, e, _⟩
      · rw [e] at hb; cases hb
      · rw [e] at hb; cases hb
      · omega
      · rw [e] at hb; have := (h4 hb).1; omega
    · exact hk _ hh hb hx
  · intro hn
    unfold NoSink at hn
    show 10 ≤ cVx barn c i g ∨ 31 + (1 - c.p) ≤ (cBump barn c i).fall + 2 * cVx barn c i g
    have hf := h.fall
    rcases hB with ⟨h1, tmr, kst, fall, _⟩ | ⟨h1, _, tmr, kst, _, _, _, fall, _⟩ |
      ⟨h1, _, _, _, _, _, _, fall, _, _, _, _, vx, _⟩ | ⟨h1, _, _, _, fall, _, _, _, vx, _⟩ <;> omega

/-! ### The classes of states -/

/-- Too high for every barn. -/
def LowY (c : Core) : Prop := 2 * c.y + 35 ≤ 170 + 9 * (1 - c.p) + c.tmr
def High (c : Core) : Prop := NoSink c ∧ ((c.tmr = 0 ∧ c.y ≤ 85) ∨ (c.tmr ≠ 0 ∧ c.kst ≠ 1 ∧ LowY c))

/-- In front of a windmill. -/
def Front (mil : Nat → Prop) (c : Core) : Prop := mil c.idx ∧
  ((c.tmr = 0 ∧ (34 ≤ c.x ∨ (32 ≤ c.x ∧ c.hit = true)) ∧ (c.vx ≤ 24 ∨ 40 + 6 * (c.vx - 24) + 3 * c.p ≤ c.x)) ∨
   (c.tmr ≠ 0 ∧ ((c.kst = 2 ∧ 67 ≤ c.x + c.tmr) ∨ (c.kst ≤ 1 ∧ 90 + c.tmr ≤ c.x))))

/-- The knock (4 down, 5 up in turn) will end above the limit `L`. -/
def Ends (L : Nat) (c : Core) : Prop := c.y + 4 * ((c.tmr + c.p) / 2) < L + 5 * ((c.tmr + 1 - c.p) / 2) ∨ LowY c

/-- The cooldown lasts longer than the way to x 48. -/
def Cool (c : Core) : Prop :=
  (10 ≤ c.vx ∧ 30 + 16 * c.x ≤ 760 + c.fx + 10 * c.cd) ∨
  (c.vx < 10 ∧ 30 + 16 * c.x + 20 * (10 - c.vx) + 10 * c.p ≤ 760 + c.fx + 10 * c.cd)

/-- At a barn that will not be counted. -/
def Done (barn : Nat → Bool) (mil : Nat → Prop) (L : Nat) (c : Core) : Prop :=
  barn c.idx = true ∧ mil ((c.idx + 1) % 64) ∧ NoSink c ∧
  ((c.tmr = 0 ∧ (c.x ≤ 47 ∨ c.y < L ∨ (c.x ≤ 58 ∧ Cool c))) ∨
   (c.tmr ≠ 0 ∧ ((c.kst ≤ 1 ∧ c.x ≤ 46 + c.tmr) ∨ (c.kst = 2 ∧ Ends L c))))

def Safe (barn : Nat → Bool) (mil : Nat → Prop) (L : Nat) (c : Core) : Prop :=
  High c ∨ Front mil c ∨ Done barn mil L c

def Pre (c : Core) : Prop := 2 ≤ c.left ∧ c.idx ≤ 17

section
variable {barn : Nat → Bool} {mil : Nat → Prop} {c d : Core} {i : Pad} {g : Bool} {b : Bump} {dx : Nat} {k : Core → Bool}

theorem knockY_not1 {kst p y : Nat} (hk : kst ≤ 2) (h1 : kst ≠ 1) (hp : p < 2) (hy : 20 ≤ y) (hy2 : y ≤ 125) :
    knockY kst p y = if p = 1 then y + 4 else y - 5 := by
  unfold knockY
  rw [ite_eq_right (by omega), ite_eq_right h1, Nat.mod_eq_of_lt hp]
  split <;> omega

theorem lowY_step (h : WF barn c) (M : More barn c i k d b) (hp : d.p = 1 - c.p) (ht : c.tmr ≠ 0) (hk : c.kst ≠ 1)
    (htd : d.tmr = c.tmr - 1) (hl : LowY c) : LowY d := by
  have := M.knocked ht
  rw [knockY_not1 (h.kst ht) hk h.p h.ylo h.yhi] at this
  have h1 := h.p; have h2 := h.ylo
  unfold LowY at *
  split at this <;> omega

theorem ends_step {L : Nat} (h : WF barn c) (M : More barn c i k d b) (hp : d.p = 1 - c.p) (ht : c.tmr ≠ 0) (hk : c.kst ≠ 1)
    (htd : d.tmr = c.tmr - 1) (hl : Ends L c) : Ends L d := by
  unfold Ends at *
  rcases hl with hl | hl
  · have := M.knocked ht
    rw [knockY_not1 (h.kst ht) hk h.p h.ylo h.yhi] at this
    have h1 := h.p; have h2 := h.ylo
    by_cases h25 : c.p = 0 ∧ c.y ≤ 25
    · right; unfold LowY; rw [ite_eq_right (by omega)] at this; omega
    · left; split at this <;> omega
  · exact .inr (lowY_step h M hp ht hk htd hl)

/-- What the contact stage does, as far as it matters here. -/
theorem bump_short (F : Frame barn c i g d b dx) :
    (c.tmr ≠ 0 ∧ d.tmr = c.tmr - 1 ∧ d.kst = c.kst ∧ d.left = c.left) ∨
    (c.tmr = 0 ∧ d.tmr = 35 ∧ d.left = c.left ∧ c.hit = true ∧ (barn c.idx = true → (d.kst = 2 ↔ 57 ≤ c.x)) ∧
      (barn c.idx = false → (d.kst = 2 ↔ 32 ≤ c.x)) ∧ d.kst ≤ 2 ∧
      (barn c.idx = true → 12 ≤ c.x ∧ c.y < barnLimit i.leftA)) ∨
    (c.tmr = 0 ∧ d.tmr = 0 ∧ barn c.idx = true ∧ c.hit = true ∧ c.cd ≤ 1 ∧ (c.x < 12 ∨ barnLimit i.leftA ≤ c.y) ∧ d.cd = 80 ∧
      (48 ≤ c.x → d.left = c.left - 1) ∧ (c.x < 48 → d.left = c.left)) ∨
    (c.tmr = 0 ∧ d.tmr = 0 ∧ (c.hit = true → barn c.idx = true) ∧ d.cd = c.cd - 1 ∧ d.left = c.left) := by
  obtain ⟨hB, -, h1, h2, h3, h4, -, -, -⟩ := F
  rcases hB with ⟨a, b1, b2, _, _, b3, _⟩ | ⟨a, b0, b1, b2, b3, b4, b5, _, _, b6, _⟩ | ⟨a, b0, b1, b2, b3, b4, _, _, b5, b6, b7, _⟩ |
    ⟨a, b0, b1, _, _, b2, b3, _⟩
  · left; omega
  · right; left; rw [h1, h2, h4]; exact ⟨a, b1, b6, b0, b3, b4, b2, b5⟩
  · right; right; left; rw [h1, h3, h4]; exact ⟨a, b4, b2, b0, b1, b3, b5, b6, b7⟩
  · right; right; right; rw [h1, h3, h4]; exact ⟨a, b1, fun e => (b0 e).2.1, b2, b3⟩

theorem speeds (h : WF barn c) (F : Frame barn c i g d b dx) (hb : i.button = false) (ht : c.tmr = 0) (ht2 : d.tmr = 0) :
    d.vx = 16 ∨ (d.vx + 1 ≤ 24 ∧ d.vx = c.vx + (1 - c.p)) ∨ (d.vx = 24 ∧ c.vx = 24) ∨ (24 ≤ d.vx ∧ d.vx + (1 - c.p) = c.vx) ∨
      (d.vx = 24 ∧ c.vx = 23) := by
  have hp := h.p
  have hs : speedX c.p c.vx i.button = if c.p = 1 then c.vx else if c.vx < 24 then c.vx + 1 else if 24 < c.vx then c.vx - 1 else c.vx := by
    unfold speedX; rw [hb, Nat.mod_eq_of_lt hp]; simp
  rcases F.vx with ⟨_, e⟩ | ⟨_, e⟩
  · exact .inl e
  · right
    have ht3 : b.tmr = 0 := by rw [← F.tmr]; exact ht2
    have : b.vx = speedX c.p c.vx i.button := by
      rcases F.bump with ⟨a, _⟩ | ⟨_, _, a, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, a, _⟩ | ⟨_, _, _, _, _, _, _, _, a, _⟩
      · exact absurd ht a
      · omega
      · exact a
      · exact a
    rw [e, this, hs]
    split
    · omega
    · split
      · omega
      · split <;> omega

theorem high_step (h : WF barn c) (F : Frame barn c i g d b dx) (M : More barn c i k d b) (hu : i.up = false)
    (hdn : i.down = false) (H : High c) : d.left = c.left ∧ High d := by
  obtain ⟨hn, H⟩ := H
  have hnd := M.sink hn
  have hL : 100 ≤ barnLimit i.leftA := by unfold barnLimit; split <;> omega
  have hS := bump_short F
  rcases H with ⟨ht, hy⟩ | ⟨ht, hk, hy⟩
  · obtain ⟨-, -, hyd⟩ := M.flying ht hnd
    have hyd := hyd hu hdn
    have hk1 := M.kind1 ht
    rcases hS with a | a | a | a
    · exact absurd ht a.1
    · refine ⟨a.2.2.1, hnd, .inr ⟨by omega, ?_, ?_⟩⟩
      · intro e; have := (hk1 (by omega) e).2; omega
      · unfold LowY; omega
    · exact ⟨a.2.2.2.2.2.2.2.2 (by omega), hnd, .inl ⟨a.2.1, by omega⟩⟩
    · exact ⟨a.2.2.2.2, hnd, .inl ⟨a.2.1, by omega⟩⟩
  · rcases hS with a | a | a | a
    · have := lowY_step h M F.p ht hk a.2.1 hy
      refine ⟨a.2.2.2, hnd, ?_⟩
      by_cases e : d.tmr = 0
      · left; refine ⟨e, ?_⟩; unfold LowY at this; omega
      · exact .inr ⟨e, by omega, this⟩
    all_goals exact absurd a.1 ht

theorem noSink_of (h : WF barn d) (h1 : d.idx ≠ 0) (h2 : d.idx = 1 → d.x ≤ 100) : NoSink d := by
  have := h.slow
  unfold NoSink; omega

theorem front_step (h : WF barn c) (hd : WF barn d) (F : Frame barn c i g d b dx) (M : More barn c i k d b) (hb : i.button = false)
    (hmil : ∀ n, mil n → barn n = false ∧ Solid k n ∧ n ≠ 0) (H : Front mil c) : d.left = c.left ∧ (High d ∨ Front mil d) := by
  obtain ⟨hm, H⟩ := H
  obtain ⟨hbn, hsol, hn0⟩ := hmil _ hm
  have hS := bump_short F
  have hfx := h.fx
  have hp := h.p
  have hvd := hd.vx
  have hpd := F.p
  rcases H with ⟨ht, hx, hv⟩ | ⟨ht, hx⟩
  · rcases hS with a | a | a | a
    · exact absurd ht a.1
    · refine ⟨a.2.2.1, .inr ?_⟩
      have hx32 : 32 ≤ c.x := by omega
      have h2 := (a.2.2.2.2.2.1 hbn).2 hx32
      rcases F.travel with ⟨n, tr1, _⟩ | ⟨tr1, tr2, tr3, tr4, tr5, tr6⟩ | ⟨tr1, tr2, _⟩
      · omega
      · exact ⟨by rw [tr6]; exact hm, .inr ⟨tr1, .inl ⟨h2, by omega⟩⟩⟩
      · omega
    · rw [hbn] at a; exact absurd a.2.2.1 (by decide)
    · have hnh : c.hit = false := by
        cases e : c.hit
        · rfl
        · have := a.2.2.1 e; rw [hbn] at this; cases this
      have hx34 : 34 ≤ c.x := by
        rcases hx with hx | hx
        · exact hx
        · rw [hnh] at hx; exact absurd hx.2 (by decide)
      refine ⟨a.2.2.2.2, ?_⟩
      have hsp := speeds h F hb ht a.2.1
      rcases F.travel with ⟨n, tr1, tr2, tr3, tr4, tr5, sh, _⟩ | ⟨tr1, _⟩ | ⟨tr1, _⟩
      · unfold Shift at sh
        have hdx : d.x + dx = c.x ∧ d.idx = c.idx := by omega
        clear sh a hx
        have hvn : d.vx ≤ 24 ∨ 40 + 6 * (d.vx - 24) + 3 * d.p ≤ d.x := by omega
        by_cases h34 : 34 ≤ d.x
        · exact .inr ⟨by rw [hdx.2]; exact hm, .inl ⟨tr1, .inl h34, hvn⟩⟩
        · have hv24 : d.vx ≤ 24 := by omega
          have h32 : 32 ≤ d.x := by omega
          cases e : d.hit
          · left
            have hns := noSink_of hd (by rw [hdx.2]; exact hn0) (fun _ => by omega)
            have := M.solid e hns (by rw [hdx.2]; exact hsol) h32 (by omega)
            exact ⟨hns, .inl ⟨tr1, by omega⟩⟩
          · exact .inr ⟨by rw [hdx.2]; exact hm, .inl ⟨tr1, .inr ⟨h32, e⟩, hvn⟩⟩
      · exact absurd a.2.1 tr1
      · exact absurd a.2.1 tr1
  · rcases hS with a | a | a | a
    · refine ⟨a.2.2.2, .inr ?_⟩
      have hvk : d.vx ≤ 16 := by
        have hk := h.kst ht
        rcases F.vx with e | e
        · omega
        · rcases F.bump with ⟨_, _, _, _, _, _, _, v2, v1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
          · by_cases e2 : c.kst = 2
            · have := v2 e2; omega
            · have := v1 e2; omega
          all_goals exact absurd e1 ht
      have hx95 := h.back ht
      rcases F.travel with ⟨n, tr1, tr2, tr3, tr4, tr5, sh, _⟩ | ⟨tr1, tr2, tr3, tr4, tr5, tr6⟩ | ⟨tr1, tr2, tr3, tr4, sh⟩
      · unfold Shift at sh
        have hdx : d.x + dx = c.x ∧ d.idx = c.idx := by omega
        exact ⟨by rw [hdx.2]; exact hm, .inl ⟨tr1, .inl (by omega), .inl (by omega)⟩⟩
      · exact ⟨by rw [tr6]; exact hm, .inr ⟨tr1, by omega⟩⟩
      · unfold Shift at sh
        have hdx : d.x + 1 = c.x ∧ d.idx = c.idx := by omega
        exact ⟨by rw [hdx.2]; exact hm, .inr ⟨tr1, by omega⟩⟩
    all_goals exact absurd a.1 ht

theorem arrive (hd : WF barn d) (hx : d.x = 159) (hm : mil d.idx) (hk : d.tmr ≠ 0 → d.kst ≤ 1 ∧ d.tmr ≤ 35) : Front mil d := by
  have h1 := hd.vx; have h2 := hd.p
  refine ⟨hm, ?_⟩
  by_cases h : d.tmr = 0
  · exact .inl ⟨h, by omega, by omega⟩
  · exact .inr ⟨h, .inr ⟨(hk h).1, by have := (hk h).2; omega⟩⟩

/-- On the way from x 58 to 48 the cooldown stays ahead. -/
theorem cool_step (h : WF barn c) (hx : 48 ≤ c.x) (hdx : d.x + dx = c.x) (hcd : d.cd = c.cd - 1) (hp : d.p = 1 - c.p)
    (hv : d.vx = 16 ∨ (d.vx + 1 ≤ 24 ∧ d.vx = c.vx + (1 - c.p)) ∨ (d.vx = 24 ∧ c.vx = 24) ∨ (24 ≤ d.vx ∧ d.vx + (1 - c.p) = c.vx) ∨
      (d.vx = 24 ∧ c.vx = 23)) (n : Nat) (n2 : d.vx ≤ n + d.vx / 16) (fx : 16 * dx + d.fx = n + c.fx) (H : Cool c) : Cool d := by
  have hfx := h.fx
  have hpp := h.p
  unfold Cool at *
  by_cases h10 : 10 ≤ d.vx
  · have hn : 10 ≤ n := by omega
    omega
  · have h1 : d.vx = c.vx + (1 - c.p) := by omega
    clear hv
    omega

/-- A barn that will not be counted stays uncounted until the windmill behind it comes. -/
theorem done_step {L : Nat} (h : WF barn c) (hd : WF barn d) (F : Frame barn c i g d b dx) (M : More barn c i k d b)
    (hu : i.up = false) (hdn : i.down = false) (hb : i.button = false) (hL : L = barnLimit i.leftA)
    (hmil : ∀ n, mil n → barn n = false ∧ Solid k n ∧ n ≠ 0) (H : Done barn mil L c) :
    d.left = c.left ∧ (Front mil d ∨ Done barn mil L d) := by
  obtain ⟨hbn, hm, hn, H⟩ := H
  have hnd := M.sink hn
  have hS := bump_short F
  have hfx := h.fx
  have hfd := hd.fx
  have hp := h.p
  have hpd := F.p
  have hdt := hd.tmr
  have hnb := (hmil _ hm).1
  have hL2 : 100 ≤ L := by rw [hL]; unfold barnLimit; split <;> omega
  rw [← hL] at hS
  -- the next object comes in
  have next : d.idx = (c.idx + 1) % 64 → d.x = (if barn ((c.idx + 1) % 64) then 183 else 159) →
      (d.tmr ≠ 0 → d.kst ≤ 1) → Front mil d := by
    intro e1 e2 e3
    rw [hnb] at e2
    exact arrive hd (by simpa using e2) (by rw [e1]; exact hm) (fun e => ⟨e3 e, hdt⟩)
  rcases H with ⟨ht, H⟩ | ⟨ht, H⟩
  · obtain ⟨-, -, hyd⟩ := M.flying ht hnd
    have hyd := hyd hu hdn
    -- no contact, or one that is not counted
    have quiet : d.tmr = 0 → d.left = c.left → (48 ≤ c.x → d.cd = c.cd - 1 ∨ c.y < L) → d.left = c.left ∧ (Front mil d ∨ Done barn mil L d) := by
      intro e1 e2 e3
      refine ⟨e2, ?_⟩
      have hsp := speeds h F hb ht e1
      rcases F.travel with ⟨n, tr1, tr2, tr3, tr4, tr5, sh, _⟩ | ⟨tr1, _⟩ | ⟨tr1, _⟩
      · rcases sh with ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩
        · right
          refine ⟨by rw [s3]; exact hbn, by rw [s3]; exact hm, hnd, .inl ⟨e1, ?_⟩⟩
          rcases H with H | H | ⟨H, H'⟩
          · left; omega
          · right; left; omega
          · by_cases h48 : 48 ≤ c.x
            · rcases e3 h48 with e3 | e3
              · exact .inr (.inr ⟨by omega, cool_step h h48 (by omega) e3 hpd hsp n tr4 tr5 H'⟩)
              · right; left; omega
            · left; omega
        · exact .inl (next s2 s3 (fun e => absurd e1 e))
      · exact absurd e1 tr1
      · exact absurd e1 tr1
    rcases hS with a | a | a | a
    · exact absurd ht a.1
    · obtain ⟨-, a1, a2, a3, a4, -, a5, a6⟩ := a
      have a4 := a4 hbn; have a6 := a6 hbn
      refine ⟨a2, .inr ?_⟩
      rcases F.travel with ⟨n, tr1, _⟩ | ⟨tr1, tr2, tr3, tr4, tr5, tr6⟩ | ⟨tr1, tr2, tr3, tr4, sh⟩
      · omega
      · refine ⟨by rw [tr6]; exact hbn, by rw [tr6]; exact hm, hnd, .inr ⟨tr1, .inr ⟨tr2, .inl ?_⟩⟩⟩
        rw [a1, hyd]; omega
      · unfold Shift at sh
        have hdx : d.x + 1 = c.x ∧ d.idx = c.idx := by omega
        exact ⟨by rw [hdx.2]; exact hbn, by rw [hdx.2]; exact hm, hnd, .inr ⟨tr1, .inl ⟨tr2, by omega⟩⟩⟩
    · obtain ⟨-, a1, -, -, a2, a3, a4, a5, a6⟩ := a
      have h48 : c.x < 48 := by
        rcases H with H | H | ⟨H, H'⟩
        · omega
        · omega
        · by_cases h48 : 48 ≤ c.x
          · unfold Cool at H'; omega
          · omega
      exact quiet a1 (a6 h48) (fun e => by omega)
    · exact quiet a.2.1 a.2.2.2.2 (fun _ => .inl a.2.2.2.1)
  · rcases hS with a | a | a | a
    · refine ⟨a.2.2.2, ?_⟩
      have hk := h.kst ht
      rcases F.travel with ⟨n, tr1, tr2, tr3, tr4, tr5, sh, _⟩ | ⟨tr1, tr2, tr3, tr4, tr5, tr6⟩ | ⟨tr1, tr2, tr3, tr4, sh⟩
      · rcases sh with ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩
        · right
          refine ⟨by rw [s3]; exact hbn, by rw [s3]; exact hm, hnd, .inl ⟨tr1, ?_⟩⟩
          rcases H with H | ⟨H, H'⟩
          · left; omega
          · right; left
            have := ends_step h M hpd ht (by omega) a.2.1 H'
            unfold Ends LowY at this; rw [tr1] at this
            have := hd.p; omega
        · exact .inl (next s2 s3 (fun e => absurd tr1 e))
      · right
        refine ⟨by rw [tr6]; exact hbn, by rw [tr6]; exact hm, hnd, .inr ⟨tr1, .inr ⟨tr2, ?_⟩⟩⟩
        rcases H with H | ⟨H, H'⟩
        · omega
        · exact ends_step h M hpd ht (by omega) a.2.1 H'
      · rcases sh with ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩
        · right
          refine ⟨by rw [s3]; exact hbn, by rw [s3]; exact hm, hnd, .inr ⟨tr1, .inl ⟨tr2, ?_⟩⟩⟩
          omega
        · exact .inl (next s2 s3 (fun _ => tr2))
    all_goals exact absurd a.1 ht

/-- **Coasting.**  A safe state stays safe, and nothing is counted. -/
theorem safe_step {L : Nat} (h : WF barn c) (hd : WF barn d) (F : Frame barn c i g d b dx) (M : More barn c i k d b)
    (hu : i.up = false) (hdn : i.down = false) (hb : i.button = false) (hL : L = barnLimit i.leftA)
    (hmil : ∀ n, mil n → barn n = false ∧ Solid k n ∧ n ≠ 0) (H : Safe barn mil L c) :
    d.left = c.left ∧ Safe barn mil L d := by
  rcases H with H | H | H
  · exact (high_step h F M hu hdn H).imp id .inl
  · refine (front_step h hd F M hb hmil H).imp id fun e => ?_
    rcases e with e | e
    · exact .inl e
    · exact .inr (.inl e)
  · exact (done_step h hd F M hu hdn hb hL hmil H).imp id .inr

/-- At most one more barn from the first 17 objects on. -/
theorem pre_step {L : Nat} (h : WF barn c) (hd : WF barn d) (F : Frame barn c i g d b dx)
    (hL : L = barnLimit i.leftA)
    (hmap : ∀ n, n ≤ 17 → barn n = true → mil (n + 1)) (h1 : barn 1 = false) (h0 : barn 0 = false) (h18 : barn 18 = false) (hm18 : mil 18)
    (H : Pre c) : d.left ≠ 0 ∧ (Safe barn mil L d ∨ Pre d) := by
  obtain ⟨hl, hi⟩ := H
  have hS := bump_short F
  have hdt := hd.tmr
  have go : d.left = c.left → d.left ≠ 0 ∧ (Safe barn mil L d ∨ Pre d) := by
    intro e
    refine ⟨by omega, ?_⟩
    have hsh : (d.idx = c.idx) ∨ (d.idx = c.idx + 1 ∧ d.x = (if barn (c.idx + 1) then 183 else 159) ∧ (d.tmr ≠ 0 → d.kst ≤ 1)) := by
      have hm : (c.idx + 1) % 64 = c.idx + 1 := by omega
      rcases F.travel with ⟨n, tr1, _, _, _, _, sh, _⟩ | ⟨_, _, _, _, _, tr6⟩ | ⟨_, tr2, _, _, sh⟩
      · rcases sh with ⟨_, _, s3⟩ | ⟨_, s2, s3⟩
        · exact .inl s3
        · rw [hm] at s2 s3; exact .inr ⟨s2, s3, fun e => absurd tr1 e⟩
      · exact .inl tr6
      · rcases sh with ⟨_, _, s3⟩ | ⟨_, s2, s3⟩
        · exact .inl s3
        · rw [hm] at s2 s3; exact .inr ⟨s2, s3, fun _ => tr2⟩
    by_cases h17 : d.idx ≤ 17
    · exact .inr ⟨by omega, h17⟩
    · left; right; left
      have h18' : c.idx + 1 = 18 := by omega
      rcases hsh with a | ⟨a, a2, a3⟩
      · omega
      · rw [h18'] at a a2; rw [h18] at a2
        exact arrive hd (by simpa using a2) (by rw [a]; exact hm18) (fun e => ⟨a3 e, hdt⟩)
  rcases hS with a | a | a | a
  · exact go a.2.2.2
  · exact go a.2.2.1
  · obtain ⟨ht, a1, a2, a3, a4, a5, a6, a7, a8⟩ := a
    by_cases h48 : 48 ≤ c.x
    · have hl1 := a7 h48
      refine ⟨by omega, .inl (.inr (.inr ?_))⟩
      have hx := h.hit a3
      have hc1 : c.idx ≠ 1 := fun e => by rw [e, h1] at a2; cases a2
      have hc0 : c.idx ≠ 0 := fun e => by rw [e, h0] at a2; cases a2
      have hL2 : 100 ≤ L := by rw [hL]; unfold barnLimit; split <;> omega
      have hLy : L ≤ c.y := by omega
      have hx58 := hx.2 a2 (by omega)
      have hm := hmap _ hi a2
      rcases F.travel with ⟨n, tr1, tr2, tr3, tr4, tr5, sh, _⟩ | ⟨tr1, _⟩ | ⟨tr1, _⟩
      · unfold Shift at sh
        have hdx : d.x + dx = c.x ∧ d.idx = c.idx := by omega
        clear sh
        have hns := noSink_of hd (by omega) (fun e => by omega)
        refine ⟨by rw [hdx.2]; exact a2, by rw [hdx.2, Nat.mod_eq_of_lt (by omega)]; exact hm, hns, .inl ⟨a1, .inr (.inr ⟨by omega, ?_⟩)⟩⟩
        have := hd.p
        unfold Cool; omega
      · exact absurd a1 tr1
      · exact absurd a1 tr1
    · exact go (a8 (by omega))
  · exact go a.2.2.2.2
end
end Barn
