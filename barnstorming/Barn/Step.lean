import Barn.Well
/-! # One frame of the core, in words that `omega` understands -/
namespace Barn

/-- The present object after a move of `dx` pixels. -/
def Shift (barn : Nat → Bool) (c d : Core) (dx : Nat) : Prop :=
  (dx ≤ c.x ∧ d.x = c.x - dx ∧ d.idx = c.idx) ∨
  (c.x < dx ∧ d.idx = (c.idx + 1) % 64 ∧ d.x = (if barn ((c.idx + 1) % 64) then 183 else 159))

/-- How the plane moves; `dx` is the number the game stores. -/
inductive Travel (barn : Nat → Bool) (c d : Core) (dx : Nat) : Prop
  | fly (n : Nat) (tmr : d.tmr = 0) (hdx : dx ≤ 3) (n1 : n ≤ d.vx) (n2 : d.vx ≤ n + d.vx / 16)
      (fx : 16 * dx + d.fx = n + c.fx) (sh : Shift barn c d dx)
      (y : c.tmr = 0 → 10 ≤ d.vx → (d.y ≤ c.y ∨ (d.y ≤ c.y + 2 ∧ n + d.vx / 16 = d.vx)))
  | back (tmr : d.tmr ≠ 0) (kst : d.kst = 2) (hdx : dx = 255) (fx : d.fx = c.fx) (x : d.x = c.x + 1) (idx : d.idx = c.idx)
  | forth (tmr : d.tmr ≠ 0) (kst : d.kst ≤ 1) (hdx : dx = 1) (fx : d.fx = c.fx) (sh : Shift barn c d 1)

structure Frame (barn : Nat → Bool) (c : Core) (i : Pad) (g : Bool) (d : Core) (b : Bump) (dx : Nat) : Prop where
  bump : BumpFacts barn c i b
  p : d.p = 1 - c.p
  tmr : d.tmr = b.tmr
  kst : d.kst = b.kst
  cd : d.cd = b.cd
  left : d.left = b.left
  vx : (g = true ∧ d.vx = 16) ∨ (g = false ∧ d.vx = b.vx)
  travel : Travel barn c d dx
  solid : d.hit = false → d.idx = 1 → 25 ≤ d.x → d.x ≤ 27 → 10 ≤ d.vx → d.y ≤ 58

theorem cMoveY_up (y d : Nat) (u v : Bool) (h : 20 ≤ y) (h2 : d ≤ 2) (h3 : y ≤ 125) :
    cMoveY y d u v ≤ y + 2 ∧ (v = false → cMoveY y d u v ≤ y) := by
  unfold cMoveY; dsimp only
  cases u <;> cases v <;> simp <;> omega

theorem step_frame (barn : Nat → Bool) (h0 : barn 0 = false) (c : Core) (i : Pad) (g : Bool) (k : Core → Bool)
    (T : TouchOK barn k) (h : WF barn c) (hl : c.left ≠ 0) (hidx : c.idx < 64) :
    Frame barn c i g (cstep barn c i g k) (cBump barn c i) (cDx barn c i g) := by
  have hB := bump_facts barn c i h
  have hwf := (step_wf barn h0 c i g k T h hl hidx).1
  have hM := move_cases barn c i g h
  have hD := dx_cases barn c i g h
  have hV := vx_facts barn c i g
  have hVY := speedY_mem c.p c.vy (cHeld c i) h.vy
  have hfy := h.fy
  have hy1 := h.ylo
  have hy2 := h.yhi
  have hyeq : (cstep barn c i g k).y =
      if (cBump barn c i).fall = 0 ∧ cVx barn c i g < 10 ∧ cY barn c i < 125 then cY barn c i + 1 else cY barn c i := rfl
  refine ⟨hB, rfl, rfl, rfl, rfl, rfl, hV, ?_, ?_⟩
  · rcases hD with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · have hg := gain_bounds (cVx barn c i g) (cHeld c i)
      have he : cE barn c i g = gain (cVx barn c i g) (cHeld c i) + c.fx := rfl
      refine .fly (gain (cVx barn c i g) (cHeld c i)) h1 (by omega) hg.1 hg.2 ?_ ?_ ?_
      · show 16 * cDx barn c i g + (if (cBump barn c i).tmr = 0 then cE barn c i g % 16 else c.fx) = _
        rw [ite_eq_left h1, h2]; omega
      · rcases hM with ⟨_, a, _, b1, b2, _⟩ | ⟨_, a, b1, b2, _⟩ | ⟨a, _⟩
        · exact .inl ⟨a, b1, b2⟩
        · exact .inr ⟨a, b2, b1⟩
        · omega
      · intro ht hv
        have hv : 10 ≤ cVx barn c i g := hv
        have hby : (cBump barn c i).y = c.y := by
          cases hB
          · exact absurd ht (by assumption)
          · assumption
          · assumption
          · assumption
        have hcy : (cstep barn c i g k).y = cY barn c i := by
          rw [hyeq, ite_eq_right (by omega)]
        have hdy : (cVy c i + c.fy) / 16 ≤ 2 := by
          show (speedY c.p c.vy (cHeld c i) + c.fy) / 16 ≤ 2; omega
        rw [hcy]
        unfold cY
        rw [hby]
        have hm := cMoveY_up c.y _ (cUp c i) (cDown c i) hy1 hdy hy2
        split
        · left; exact Nat.le_refl _
        · cases hdn : cDown c i
          · left; rw [hdn] at hm; exact hm.2 rfl
          · right; rw [hdn] at hm
            refine ⟨hm.1, ?_⟩
            show gain (cVx barn c i g) (cHeld c i) + cVx barn c i g / 16 = cVx barn c i g
            unfold gain cHeld; rw [hdn]; simp; omega
    · rcases hM with ⟨a, _⟩ | ⟨a, _⟩ | ⟨_, _, _, a, b, _⟩
      · omega
      · omega
      · refine .back h1 h2 h3 ?_ a b
        show (if (cBump barn c i).tmr = 0 then cE barn c i g % 16 else c.fx) = c.fx
        rw [ite_eq_right h1]
    · refine .forth h1 h2 h3 ?_ ?_
      · show (if (cBump barn c i).tmr = 0 then cE barn c i g % 16 else c.fx) = c.fx
        rw [ite_eq_right h1]
      · rcases hM with ⟨_, a, _, b1, b2, _⟩ | ⟨_, a, b1, b2, _⟩ | ⟨a, _⟩
        · exact .inl ⟨by omega, by rw [show (cstep barn c i g k).x = (cMove barn c i g).x from rfl, b1, h3], b2⟩
        · exact .inr ⟨by omega, b2, b1⟩
        · omega
  · intro hh h1 h2 h3 hv
    have hv : 10 ≤ cVx barn c i g := hv
    have hhit : (cstep barn c i g k).hit = ((cMove barn c i g).hit || k (cMove barn c i g)) := rfl
    rw [hhit, Bool.or_eq_false_iff] at hh
    have hcy : (cstep barn c i g k).y = cY barn c i := by
      rw [hyeq, ite_eq_right (by omega)]
    have := hwf.yhi
    by_cases h59 : 59 ≤ cY barn c i
    · have := T.solid (cMove barn c i g) h1 h59 (by show cY barn c i ≤ 125; omega) h2 h3
      rw [hh.2] at this; cases this
    · omega

end Barn
