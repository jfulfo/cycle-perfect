import Barn.Coast
import Barn.First
/-!
# From the ninth count to the end of a movie of 833 frames

The ninth count comes in frame 828 of the play or later, and the last frame of the movie is frame 831 at best.  A tenth
count while coasting would need a knock back under the higher limit (left switch in A), a switch back to B, and a knock
that ends at height 100 or lower down.

* Count in frame 828: the knock starts in 829 and takes 22 pixels.  The plane touched the barn at x 58, so at height 117 or
  above; it is at 121 at most when the knock has begun, and that ends at 99.  **One pixel lower would do.**
* Count in frame 829: the knock starts in 830; the switch has to go to A in 830 and cannot be back in B by 831.
* If the switch is in A at the count, the plane is at height 121 or lower down, where it touches at x 57 only: too late
  to be knocked back.
-/
namespace Barn
set_option maxHeartbeats 4000000

theorem limit_eq (a : Bool) : barnLimit a = if a = true then 121 else 100 := rfl

/-- After frame `t` of the play, the ninth barn counted.  `A`: left switch, `q`: its key is pressed in frame `t`. -/
structure Tail (barn : Nat → Bool) (t : Nat) (A q : Bool) (c : Core) : Prop where
  left : c.left = 1
  idx : c.idx = 2
  t1 : 828 ≤ t
  t2 : t ≤ 831
  xlo : 45 + 3 * 828 ≤ c.x + 3 * t
  st : (c.tmr = 0 ∧ 16 ≤ c.vx ∧ 908 ≤ c.cd + t ∧
        (c.x ≤ 56 ∨ (c.x ≤ 58 ∧ ((t = 828 ∧ c.x ≤ 57 ∧ 98 ≤ c.y ∧ c.y ≤ 119 ∧ 17 ≤ c.vx) ∨ (t = 829 ∧ A = false) ∨ 830 ≤ t)))) ∨
      (864 ≤ c.tmr + t ∧ c.tmr ≤ 35 ∧ ((c.kst ≤ 1 ∧ c.x ≤ 46 + c.tmr) ∨ (c.kst = 2 ∧ (Ends 100 c ∨
        (Ends 121 c ∧ A = true ∧ ((t = 830 ∧ q = true) ∨ t = 831)))))) 

theorem ends_mono {c : Core} {L L' : Nat} (h : L ≤ L') (H : Ends L c) : Ends L' c := by
  unfold Ends at *; rcases H with H | H
  · left; omega
  · exact .inr H

section
variable {barn : Nat → Bool} {mil : Nat → Prop} {c d : Core} {i : Pad} {g : Bool} {b : Bump} {dx : Nat} {k : Core → Bool} {t : Nat}
  {LB : Nat → Prop} {LF : Prop}

/-- Only a plane right in front of the first barn can have its ninth barn counted in time. -/
theorem count_near (M : Map barn) (h : WF barn c) (P : Phase 1 t c dx LB LF) (ht : t ≤ 830) (hl : c.left = 2)
    (h0 : c.tmr = 0) (hb : barn c.idx = true) (hh : c.hit = true) (hcd : c.cd ≤ 1) (hy : 100 ≤ c.y) (hx : 48 ≤ c.x) :
    c.idx = 2 ∧ c.x ≤ 58 ∧ c.cd = 0 ∧ 17 ≤ c.vx := by
  have hx58 := (h.hit hh).2 hb hy
  have hfx := h.fx
  cases P with
  | near _ _ _ idx _ x2 _ _ _ later =>
    have := later (by omega)
    exact ⟨idx, x2, this.1, by omega⟩
  | past _ _ far =>
    rcases far with ⟨_, h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩
    · omega
    · rw [h1, M.b3] at hb; cases hb
    · omega
  | _ => omega

theorem tail_start (M : Map barn) (h : WF barn c) (hd : WF barn d) (F : Frame barn c i g d b dx) (Mo : More barn c i k d b)
    {dx0 : Nat} (P : Phase 1 t c dx0 LB LF) (ht : t ≤ 830) (hlow : g = true → c.y ≤ 66)
    (edge : c.hit = true → barn c.idx = true → c.x = 58 → c.cd = 0 → c.y ≤ 117) (hl : 1 < c.left) (hl' : d.left ≤ 1)
    (h911 : 911 ≤ t + 1 + 83) (q : Bool) : Tail barn (t + 1) i.leftA q d := by
  have hp := h.p
  have hfd := hd.fx
  rcases bump_short F with a | a | a | a
  · omega
  · omega
  · obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ := a
    have hx : 48 ≤ c.x := by
      by_cases e : 48 ≤ c.x
      · exact e
      · have := a8 (by omega); omega
    have hlim := limit_eq i.leftA
    have hy : 100 ≤ c.y := by rw [hlim] at a5; split at a5 <;> omega
    have hl2 : c.left = 2 := by have := a7 hx; omega
    obtain ⟨n1, n2, n3, n4⟩ := count_near M h P ht hl2 a0 a2 a3 a4 hy hx
    have hv : 17 ≤ d.vx ∧ d.vx ≤ 37 := by
      refine ⟨?_, hd.vx⟩
      rcases F.vx with ⟨e, _⟩ | ⟨_, e⟩
      · have := hlow e; omega
      · have hs := speedX_bounds c.p c.vx i.button h.vx
        rcases F.bump with ⟨e1, _⟩ | ⟨_, _, e1, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, e1, _⟩ | ⟨_, _, _, _, _, _, _, _, e1, _⟩
        · exact absurd a0 e1
        · have := F.tmr; omega
        · omega
        · omega
    have hns := noSink_of hd (by
      rcases F.travel with ⟨n, _, _, _, _, _, sh, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
      · unfold Shift at sh; omega
      · exact absurd a1 e
      · exact absurd a1 e) (fun e => by
      rcases F.travel with ⟨n, _, _, _, _, _, sh, _⟩ | ⟨e', _⟩ | ⟨e', _⟩
      · unfold Shift at sh; omega
      · exact absurd a1 e'
      · exact absurd a1 e')
    obtain ⟨y1, y2, -⟩ := Mo.flying a0 hns
    have hedge := edge a3 a2
    have hfx := h.fx
    rcases F.travel with ⟨n, tr1, tr2, tr3, tr4, tr5, sh, _⟩ | ⟨tr1, _⟩ | ⟨tr1, _⟩
    · unfold Shift at sh
      have hdx : d.x + dx = c.x ∧ d.idx = c.idx := by omega
      clear sh
      have hdx1 : 1 ≤ dx := by omega
      refine ⟨by have := a7 hx; omega, by omega, by omega, by omega, by omega, .inl ⟨a1, by omega, by omega, ?_⟩⟩
      by_cases h56 : d.x ≤ 56
      · exact .inl h56
      · right
        have h58 : c.x = 58 := by omega
        have := hedge h58 n3
        refine ⟨by omega, ?_⟩
        by_cases e1 : t = 827
        · left; omega
        · by_cases e2 : t = 828
          · right; left
            refine ⟨by omega, ?_⟩
            cases e : i.leftA
            · rfl
            · rw [hlim, e] at a5; simp at a5; omega
          · right; right; omega
    · exact absurd a1 tr1
    · exact absurd a1 tr1
  · omega

theorem tail_step (h2 : barn 2 = true) (h : WF barn c) (hd : WF barn d) (F : Frame barn c i g d b dx) (Mo : More barn c i k d b)
    (hp : c.p = (t + 1) % 2) (hlow : g = true → c.y ≤ 66) {A q q' : Bool} (hA : i.leftA = (A ^^ (q' && !q))) (ht : t ≤ 830)
    (T : Tail barn t A q c) : Tail barn (t + 1) i.leftA q' d := by
  obtain ⟨left, idx, t1, t2, xlo, st⟩ := T
  have hfx := h.fx
  have hfd := hd.fx
  have hdp := F.p
  have hlim := limit_eq i.leftA
  have hdt := hd.tmr
  have hb : barn c.idx = true := by rw [idx]; exact h2
  rcases st with ⟨tmr, v, cd, hx⟩ | ⟨tmr, tmr2, st⟩
  · have hx58 : c.x ≤ 58 := by omega
    -- no more counts, and no other object
    have hmove : d.idx = 2 ∧ ((d.x + dx = c.x ∧ dx ≤ 3 ∧ d.tmr = 0) ∨ (d.x = c.x + 1 ∧ d.tmr ≠ 0 ∧ d.kst = 2) ∨
        (d.x + 1 = c.x ∧ d.tmr ≠ 0 ∧ d.kst ≤ 1)) := by
      rcases F.travel with ⟨n, tr1, tr2, tr3, tr4, tr5, sh, _⟩ | ⟨tr1, tr2, tr3, tr4, tr5, tr6⟩ | ⟨tr1, tr2, tr3, tr4, sh⟩
      · unfold Shift at sh; omega
      · omega
      · unfold Shift at sh; omega
    have hns := noSink_of hd (by omega) (fun e => by omega)
    obtain ⟨y1, y2, -⟩ := Mo.flying tmr hns
    rcases bump_short F with a | a | a | a
    · exact absurd tmr a.1
    · -- a knock starts
      obtain ⟨-, a1, a2, a3, a4, -, a5, a6⟩ := a
      have a4 := a4 hb
      have a6 := (a6 hb).2
      rw [hlim] at a6
      refine ⟨by omega, hmove.1, by omega, by omega, by omega, .inr ⟨by omega, by omega, ?_⟩⟩
      by_cases h57 : 57 ≤ c.x
      · right
        refine ⟨a4.2 h57, ?_⟩
        have hx := hx.resolve_left (by omega)
        obtain ⟨-, hx⟩ := hx
        cases e : i.leftA
        · left; left; rw [e] at a6; simp at a6
          rw [a1]; omega
        · rw [e] at a6; simp at a6
          rcases hx with hx | hx | hx
          · left; left; rw [a1]; omega
          · right
            refine ⟨.inl (by rw [a1]; omega), rfl, .inl ⟨by omega, ?_⟩⟩
            rw [hx.2, e] at hA
            cases q' <;> cases q <;> simp at hA ⊢
          · right; exact ⟨.inl (by rw [a1]; omega), rfl, .inr (by omega)⟩
      · left; omega
    · omega
    · obtain ⟨-, a1, -, a2, a3⟩ := a
      have hsp : 16 ≤ d.vx := by
        rcases F.vx with ⟨_, e⟩ | ⟨_, e⟩
        · omega
        · have hs := speedX_bounds c.p c.vx i.button h.vx
          rcases F.bump with ⟨e1, _⟩ | ⟨_, _, e1, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, e1, _⟩ | ⟨_, _, _, _, _, _, _, _, e1, _⟩
          · exact absurd tmr e1
          · have := F.tmr; omega
          · omega
          · omega
      refine ⟨by omega, hmove.1, by omega, by omega, by omega, .inl ⟨a1, hsp, by omega, ?_⟩⟩
      rcases hx with hx | ⟨_, hx | hx | hx⟩
      · left; omega
      · left
        have hv17 : 17 ≤ d.vx := by
          rcases F.vx with ⟨e, _⟩ | ⟨_, e⟩
          · have := hlow e; omega
          · have hs := speedX_bounds c.p c.vx i.button h.vx
            rcases F.bump with ⟨e1, _⟩ | ⟨_, _, e1, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, e1, _⟩ | ⟨_, _, _, _, _, _, _, _, e1, _⟩
            · exact absurd tmr e1
            · have := F.tmr; omega
            · omega
            · omega
        have := hd.vx
        rcases F.travel with ⟨n, tr1, tr2, tr3, tr4, tr5, sh, _⟩ | ⟨tr1, _⟩ | ⟨tr1, _⟩
        · omega
        · exact absurd a1 tr1
        · exact absurd a1 tr1
      · right; exact ⟨by omega, .inr (.inr (by omega))⟩
      · right; exact ⟨by omega, .inr (.inr (by omega))⟩
  · have ht0 : c.tmr ≠ 0 := by omega
    have hk := h.kst ht0
    rcases bump_short F with a | a | a | a
    · obtain ⟨-, a1, a2, a3⟩ := a
      have hd0 : d.tmr ≠ 0 := by omega
      have hmove : d.idx = 2 ∧ ((d.x = c.x + 1 ∧ d.kst = 2) ∨ (d.x + 1 = c.x ∧ d.kst ≤ 1)) := by
        rcases F.travel with ⟨n, tr1, _⟩ | ⟨tr1, tr2, tr3, tr4, tr5, tr6⟩ | ⟨tr1, tr2, tr3, tr4, sh⟩
        · exact absurd tr1 hd0
        · omega
        · unfold Shift at sh; omega
      refine ⟨by omega, hmove.1, by omega, by omega, by omega, .inr ⟨by omega, by omega, ?_⟩⟩
      rcases st with st | ⟨st, st' | ⟨s1, s2, s3⟩⟩
      · left; omega
      · right; exact ⟨by omega, .inl (ends_step h Mo hdp ht0 (by omega) a1 st')⟩
      · right
        refine ⟨by omega, .inr ⟨ends_step h Mo hdp ht0 (by omega) a1 s1, ?_, .inr (by omega)⟩⟩
        have hq : q = true := by
          rcases s3 with s3 | s3
          · exact s3.2
          · omega
        rw [hA, s2, hq]; simp
    all_goals exact absurd a.1 ht0

/-- Wherever the movie ends, nothing more is counted. -/
theorem tail_done {A q : Bool} (h : WF barn c) (h2 : barn 2 = true) (h3 : mil 3) (T : Tail barn t A q c) :
    Safe barn mil (barnLimit A) c := by
  obtain ⟨left, idx, t1, t2, xlo, st⟩ := T
  have hL : 100 ≤ barnLimit A := by unfold barnLimit; split <;> omega
  refine .inr (.inr ⟨by rw [idx]; exact h2, by rw [idx]; exact h3, noSink_of h (by omega) (fun e => by omega), ?_⟩)
  rcases st with ⟨tmr, v, cd, hx⟩ | ⟨tmr, tmr2, st⟩
  · refine .inl ⟨tmr, .inr (.inr ⟨by omega, .inl ⟨by omega, by omega⟩⟩)⟩
  · refine .inr ⟨by omega, ?_⟩
    rcases st with st | ⟨st, st' | ⟨s1, s2, -⟩⟩
    · exact .inl st
    · exact .inr ⟨st, ends_mono hL st'⟩
    · right; refine ⟨st, ?_⟩; rw [s2]; exact s1
end
end Barn
