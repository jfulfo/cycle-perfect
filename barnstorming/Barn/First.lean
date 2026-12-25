import Barn.Approach
/-!
# No useful first count up to frame 163

A plane that is slow enough to be knocked back at the first barn has at most `dist t` sixteenths of a pixel behind it.
It has to be at height 58 or above at the windmill and at 100 or below at the barn.  Coming down 42 pixels costs at least
42 sixteenths, because the stick slows the plane down by 2 in every frame in which it falls by at most 2 pixels.
-/
namespace Barn
set_option maxHeartbeats 4000000
section
variable {barn : Nat → Bool} {c d : Core} {i : Pad} {g : Bool} {b : Bump} {dx dx' : Nat} {r t : Nat}
  {LB LB' : Nat → Prop} {LF LF' : Prop}

theorem top_eq (t : Nat) : top t = min (t / 2) (min 37 (114 - t / 2)) := rfl
theorem dist_succ (t : Nat) : dist (t + 1) = dist t + top (t + 1) := rfl

theorem next_down (hr : r ≤ 1) (M : Map barn) (hp : c.p = (t + 1) % 2) (hw : WF barn c) (hd : d.fx < 16)
    (F : Frame barn c i g d b dx') (GG : GeeseOK t c d g dx LB LF LB' LF')
    (ht : t ≤ 162) (left : c.left = 10) (tmr : c.tmr = 0) (idx : c.idx = 2) (x : 48 ≤ c.x)
    (v1 : c.vx ≤ top t) (v2 : 16 ≤ c.vx) (far0 : 5504 + c.fx ≤ dist t + 16 * c.x)
    (far : 5504 + c.fx + c.y ≤ dist t + 58 + 16 * c.x) : Next r t d dx' LB' LF' := by
  have hfx := hw.fx; have hy20 := hw.ylo; have hx := hw.x
  have F0 := F
  obtain ⟨hD1, hD2, hD3, -⟩ := dist_facts t (by omega)
  have hD2 := hD2 (by omega)
  have hD3 := hD3 (by omega)
  obtain ⟨hB, fp, ftmr, fkst, fcd, fleft, fvx, ftr, -⟩ := F
  rcases barn_bump hw (by rw [idx]; exact M.b2) hB with h | h | h | h
  · exact absurd tmr h.1
  · exact enter_knock hr hw F0 GG (by omega) (by omega) idx (by omega) (.inl (by omega)) h
  · omega
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have hv := free_speed h5 fvx
    clear h5 fvx
    have ht1 := top_eq t
    have ht2 := top_eq (t + 1)
    have hds := dist_succ t
    have hv16 : 16 ≤ d.vx ∧ d.vx ≤ 37 ∧ (d.vx ≤ top (t + 1) ∨ (155 ≤ t ∧ 115 ≤ d.vx + (t + 1) / 2)) := by
      rcases hv with hv | hv <;> omega
    clear hv ht1 v1 v2
    rcases ftr with ⟨n, tr1, tr2, tr3, tr4, tr5, sh, hy⟩ | ⟨tr1, _⟩ | ⟨tr1, _⟩
    · have hy := hy tmr (by omega)
      unfold Shift at sh
      have hdx : d.x = c.x - dx' ∧ d.idx = 2 := by omega
      clear sh
      by_cases h48 : 48 ≤ d.x
      · by_cases h163 : t + 1 ≤ 162
        · right
          rcases hv16 with ⟨v, v', hv | hv⟩
          · have hcost : n + d.y ≤ c.y + top (t + 1) := by omega
            exact .down h163 (by omega) tr1 hdx.2 h48 hv v (by omega) (by omega)
          · exact .rush h163 (by omega) (by omega) tr1 v (.inr (.inr ⟨hdx.2, h48, by omega⟩)) (.inl hv.2)
        · by_cases h59 : 59 ≤ d.x
          · right
            exact .late (by omega) (.inl ⟨by omega, by omega⟩) (fun e => by omega) (fun e => by omega) (fun _ e => .inl hv16.1)
              (fun e => absurd tr1 e)
          · exact enter_near hr hd (by omega) tr1 hdx.2 (by omega) (by omega) hv16.1 (by omega)
      · exact enter_past hr hd (by omega) (by omega) hdx.2 (by omega) (.inl ⟨tr1, .inl (by omega)⟩) (by omega)
    · omega
    · omega

/-- Speeds before the first contact. -/
theorem early_speed (hp : c.p = (t + 1) % 2) (hc : c.vx ≤ top t) (v2 : min 16 (t / 2) ≤ c.vx) (hg : t < 32 → g = false)
    (ht : t ≤ 162)
    (hv : (g = true ∧ d.vx = 16) ∨ (g = false ∧ d.vx ≤ 37 ∧ d.vx ≤ c.vx + (1 - c.p) ∧ c.vx ≤ d.vx + (1 - c.p) ∧
      (c.vx < 24 → d.vx = c.vx + (1 - c.p)))) :
    d.vx ≤ 37 ∧ min 16 ((t + 1) / 2) ≤ d.vx ∧ (d.vx ≤ top (t + 1) ∨ (155 ≤ t ∧ 115 ≤ d.vx + (t + 1) / 2)) := by
  have ht1 := top_eq t
  have ht2 := top_eq (t + 1)
  rcases hv with ⟨e, hv⟩ | hv
  · have : 32 ≤ t := by
      by_cases h : t < 32
      · have := hg h; rw [e] at this; cases this
      · omega
    omega
  · omega

theorem next_mill (_ : r ≤ 1) (M : Map barn) (hp : c.p = (t + 1) % 2) (hw : WF barn c)
    (F : Frame barn c i g d b dx') (GG : GeeseOK t c d g dx LB LF LB' LF')
    (ht : t ≤ 162) (left : c.left = 10) (tmr : c.tmr = 0) (idx : c.idx = 1)
    (v1 : c.vx ≤ top t) (v2 : min 16 (t / 2) ≤ c.vx) (far : 2560 + c.fx ≤ dist t + 16 * c.x)
    (low : c.hit = false → c.x ≤ 27 → 2560 + c.fx + c.y ≤ dist t + 58 + 16 * c.x) : Next r t d dx' LB' LF' := by
  have hfx := hw.fx; have hy20 := hw.ylo
  obtain ⟨-, hD2, hD3, hD4⟩ := dist_facts t (by omega)
  obtain ⟨hB, fp, ftmr, fkst, fcd, fleft, fvx, ftr, hsol⟩ := F
  rcases mill_bump hw (by rw [idx]; exact M.b1) hB with h | h | h
  · exact absurd tmr h.1
  · have hD2 := hD2 (by omega)
    right
    rcases ftr with ⟨n, tr1, _⟩ | ⟨tr1, tr2, tr3, tr4, tr5, tr6⟩ | ⟨tr1, tr2, tr3, tr4, sh⟩
    · omega
    · exact .late (by omega) (by omega) (fun e => by omega) (fun e => by omega) (fun _ e => by omega) (fun _ e => by omega)
    · unfold Shift at sh
      exact .late (by omega) (by omega) (fun e => by omega) (fun e => by omega) (fun e => absurd e tr1) (fun _ e => by omega)
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    have low := low h2
    have hv := early_speed hp v1 v2 GG.early ht (free_speed h6 fvx)
    clear h6 fvx
    have ht2 := top_eq (t + 1)
    have hds := dist_succ t
    rcases ftr with ⟨n, tr1, tr2, tr3, tr4, tr5, sh, hy⟩ | ⟨tr1, _⟩ | ⟨tr1, _⟩
    · have hy := hy tmr
      unfold Shift at sh; rw [spawn2 M idx] at sh
      right
      by_cases h163 : t + 1 ≤ 162
      · rcases hv with ⟨v, v', hv | hv⟩
        · rcases sh with sh | sh
          · refine .mill h163 (by omega) tr1 (by omega) hv v' (by omega) (fun e1 e2 => ?_)
            by_cases h27 : c.x ≤ 27
            · have := low h27
              have hD3 := hD3 (by omega)
              have hy := hy (by omega)
              have hcost : n + d.y ≤ c.y + top (t + 1) := by omega
              omega
            · obtain ⟨-, -, hD3', -⟩ := dist_facts (t + 1) (by omega)
              have hD3' := hD3' (by omega)
              have := hsol e1 (by omega) (by omega) e2 (by omega)
              omega
          · have := low (by omega)
            have hD3 := hD3 (by omega)
            have hy := hy (by omega)
            have hcost : n + d.y ≤ c.y + top (t + 1) := by omega
            exact .down h163 (by omega) tr1 (by omega) (by omega) hv (by omega) (by omega) (by omega)
        · have hD4 := hD4 (by omega)
          refine .rush h163 (by omega) (by omega) tr1 (by omega) ?_ (.inl hv.2)
          rcases sh with sh | sh
          · right; left; omega
          · right; right; omega
      · exact .late (by omega) (.inl ⟨by omega, by omega⟩) (fun e => by omega) (fun e => by omega) (fun _ e => .inl (by omega))
          (fun e => absurd tr1 e)
    · omega
    · omega

theorem next_start (M : Map barn) (hp : c.p = (t + 1) % 2) (hw : WF barn c)
    (F : Frame barn c i g d b dx') (GG : GeeseOK t c d g dx LB LF LB' LF')
    (ht : t ≤ 162) (left : c.left = 10) (tmr : c.tmr = 0) (idx : c.idx = 0) (x : c.x = 0)
    (v1 : c.vx ≤ top t) (v2 : min 16 (t / 2) ≤ c.vx) (far : c.fx ≤ dist t) : Next r t d dx' LB' LF' := by
  have hfx := hw.fx
  obtain ⟨hB, fp, ftmr, fkst, fcd, fleft, fvx, ftr, hsol⟩ := F
  rcases mill_bump hw (by rw [idx]; exact M.b0) hB with h | h | h
  · exact absurd tmr h.1
  · omega
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    have hv := early_speed hp v1 v2 GG.early ht (free_speed h6 fvx)
    clear h6 fvx
    have ht2 := top_eq (t + 1)
    have hds := dist_succ t
    rcases ftr with ⟨n, tr1, tr2, tr3, tr4, tr5, sh, hy⟩ | ⟨tr1, _⟩ | ⟨tr1, _⟩
    · clear hy
      unfold Shift at sh; rw [spawn1 M idx] at sh
      right
      by_cases h163 : t + 1 ≤ 162
      · rcases hv with ⟨v, v', hv | hv⟩
        · rcases sh with sh | sh
          · exact .start h163 (by omega) tr1 (by omega) (by omega) hv v' (by omega)
          · exact .mill h163 (by omega) tr1 (by omega) hv v' (by omega) (fun _ _ => by omega)
        · refine .rush h163 (by omega) (by omega) tr1 (by omega) ?_ (.inl hv.2)
          rcases sh with sh | sh
          · left; omega
          · right; left; omega
      · exact .late (by omega) (.inl ⟨by omega, by omega⟩) (fun e => ⟨by omega, tr1⟩) (fun e => by omega) (fun _ e => by omega)
          (fun e => absurd tr1 e)
    · omega
    · omega

/-- **One frame.**  A phase is followed by a phase, unless the last count comes, and then it is late enough. -/
theorem next_phase (hr : r ≤ 1) (M : Map barn) (hp : c.p = (t + 1) % 2) (hw : WF barn c) (hd : d.fx < 16)
    (F : Frame barn c i g d b dx') (GG : GeeseOK t c d g dx LB LF LB' LF') (P : Phase r t c dx LB LF) :
    Next r t d dx' LB' LF' := by
  cases P with
  | start => exact next_start M hp hw F GG ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
  | mill ht left tmr idx v1 v2 far low => exact next_mill hr M hp hw F GG ht left tmr idx v1 v2 far low
  | down ht left tmr idx x v1 v2 far0 far => exact next_down hr M hp hw hd F GG ht left tmr idx x v1 v2 far0 far
  | rush ht ht2 left tmr v2 far why => exact next_rush hr M hp hw hd F GG ht ht2 left tmr v2 far why
  | late left far x0 x v0 v1 => exact next_late hr M hw hd F GG left far x0 x v0 v1
  | near left left10 tmr idx x x2 v pay even later => exact next_near hr M hp hw hd F GG left left10 tmr idx x x2 v pay even later
  | wait left left10 tmr idx x x2 v cd u hu pay => exact next_wait hr M hw hd F GG left left10 tmr idx x x2 v cd u hu pay
  | back left left10 s a u ht a1 a2 tmr kst idx hdx lanes hu x pay cda =>
      exact next_back hw M hd F GG left left10 s a u ht a1 a2 tmr kst idx hdx lanes hu x pay cda
  | fly left left10 s m u ht tmr idx x0 hu v1 v2 x pay lanes cdm v3 =>
      exact next_fly hr M hp hw hd F GG left left10 s m u ht tmr idx x0 hu v1 v2 x pay lanes cdm v3
  | past left left10 far => exact next_past hr M F hw left left10 far
  | far left left10 pay => exact next_far hr F hw left left10 pay
end
end Barn
