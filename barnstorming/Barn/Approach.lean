import Barn.Loop
/-! # The way to the first barn -/
namespace Barn
set_option maxHeartbeats 4000000
section
variable {barn : Nat → Bool} {c d : Core} {i : Pad} {g : Bool} {b : Bump} {dx dx' : Nat} {r t : Nat}
  {LB LB' : Nat → Prop} {LF LF' : Prop}

theorem spawn1 (M : Map barn) {n : Nat} (h : n = 0) : (if barn ((n + 1) % 64) then 183 else 159) = 159 := by
  subst h; simp [M.b1]
theorem spawn2 (M : Map barn) {n : Nat} (h : n = 1) : (if barn ((n + 1) % 64) then 183 else 159) = 183 := by
  subst h; simp [M.b2]

/-- Speed after a frame without contact. -/
theorem free_speed {c d : Core} {b : Bump} {g : Bool} (h : Steer c b.vx)
    (fvx : (g = true ∧ d.vx = 16) ∨ (g = false ∧ d.vx = b.vx)) :
    (g = true ∧ d.vx = 16) ∨ (g = false ∧ d.vx ≤ 37 ∧ d.vx ≤ c.vx + (1 - c.p) ∧ c.vx ≤ d.vx + (1 - c.p) ∧
      (c.vx < 24 → d.vx = c.vx + (1 - c.p))) := by
  unfold Steer at h
  rcases fvx with h1 | ⟨h1, h2⟩
  · exact .inl h1
  · exact .inr ⟨h1, by rw [h2]; exact h⟩

/-- Arriving at the first barn after frame 162. -/
theorem enter_near (hr : r ≤ 1) (hfx : d.fx < 16) (left : d.left = 10) (tmr : d.tmr = 0) (idx : d.idx = 2) (x : 45 ≤ d.x)
    (x2 : d.x ≤ 58) (v : 16 ≤ d.vx) (ht : 162 ≤ t) : Next r t d dx' LB' LF' := by
  by_cases h48 : 48 ≤ d.x
  · right; exact .near (by omega) (by omega) tmr idx h48 x2 v (by omega) (fun _ => by omega) (fun e => by omega)
  · exact enter_past hr hfx (by omega) (by omega) idx x (.inl ⟨tmr, .inl (by omega)⟩) (by omega)

theorem next_late (hr : r ≤ 1) (M : Map barn) (hw : WF barn c) (hd : d.fx < 16) (F : Frame barn c i g d b dx')
    (GG : GeeseOK t c d g dx LB LF LB' LF') (left : c.left = 10)
    (far : (163 ≤ t ∧ c.idx ≤ 2) ∨ (c.idx = 1 ∧ 3979 + c.fx ≤ 37 * t + 21 * c.tmr + 16 * c.x) ∨
        (c.idx = 2 ∧ 6923 + c.fx ≤ 37 * t + 21 * c.tmr + 16 * c.x))
    (x0 : c.idx = 0 → c.x = 0 ∧ c.tmr = 0)
    (x : c.idx = 2 → 59 ≤ c.x)
    (v0 : c.tmr = 0 → c.idx = 2 → 16 ≤ c.vx ∨ 60 + 2 * (16 - c.vx) + c.p ≤ c.x + 1)
    (v1 : c.tmr ≠ 0 → c.idx = 2 → c.kst ≤ 1 ∧ 110 + c.tmr ≤ c.x) : Next r t d dx' LB' LF' := by
  have hfx := hw.fx; have hp2 := hw.p
  have hi : c.idx = 0 ∨ c.idx = 1 ∨ c.idx = 2 := by omega
  rcases hi with hi | hi | hi
  · obtain ⟨hB, fp, ftmr, fkst, fcd, fleft, fvx, ftr, -⟩ := F
    have h0 := x0 hi
    have h163 : 163 ≤ t := by omega
    rcases mill_bump hw (by rw [hi]; exact M.b0) hB with h | h | h
    · exact absurd h0.2 h.1
    · omega
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      right
      rcases ftr with ⟨n, tr1, tr2, tr3, tr4, tr5, sh, _⟩ | ⟨tr1, _⟩ | ⟨tr1, _⟩
      · unfold Shift at sh; rw [spawn1 M hi] at sh
        exact .late (by omega) (.inl ⟨by omega, by omega⟩) (fun e => ⟨by omega, tr1⟩) (fun e => by omega) (fun _ e => by omega)
          (fun e => absurd tr1 e)
      · omega
      · omega
  · obtain ⟨hB, fp, ftmr, fkst, fcd, fleft, fvx, ftr, -⟩ := F
    have hB := mill_bump hw (by rw [hi]; exact M.b1) hB
    have hs : b.left = 10 ∧ ((b.tmr = 0 ∧ c.tmr ≤ 1 ∧ b.vx ≤ 37 ∧ (c.tmr = 1 → b.vx ≤ 16)) ∨
        (b.tmr ≠ 0 ∧ c.tmr ≤ b.tmr + 1 ∧ b.tmr ≤ 35)) := by
      have := hw.tmr
      unfold Going Steer at hB; rcases hB with h | h | h <;> omega
    clear hB
    have hv : b.tmr = 0 → d.vx ≤ 37 ∧ (c.tmr = 1 → d.vx ≤ 16) := by rcases fvx with h | h <;> omega
    clear fvx x0 x v0 v1   -- about other values of `idx`; every `omega` below would split them
    replace far : 163 ≤ t ∨ 3979 + c.fx ≤ 37 * t + 21 * c.tmr + 16 * c.x := by omega
    right
    rcases ftr with ⟨n, tr1, tr2, tr3, tr4, tr5, sh, _⟩ | ⟨tr1, tr2, tr3, tr4, tr5, tr6⟩ | ⟨tr1, tr2, tr3, tr4, sh⟩
    · unfold Shift at sh; rw [spawn2 M hi] at sh
      rcases sh with sh | sh
      · exact .late (by omega) (by omega) (fun e => by omega) (fun e => by omega) (fun _ e => by omega) (fun e => absurd tr1 e)
      · exact .late (by omega) (by omega) (fun e => by omega) (fun e => by omega) (fun _ e => by omega) (fun e => absurd tr1 e)
    · exact .late (by omega) (by omega) (fun e => by omega) (fun e => by omega) (fun _ e => by omega) (fun _ e => by omega)
    · unfold Shift at sh; rw [spawn2 M hi] at sh
      have h35 : d.tmr ≤ 35 := by omega
      rcases sh with sh | sh
      · exact .late (by omega) (by omega) (fun e => by omega) (fun e => by omega) (fun e => absurd e tr1) (fun _ e => by omega)
      · exact .late (by omega) (by omega) (fun e => by omega) (fun e => by omega) (fun e => absurd e tr1)
          (fun _ e => ⟨tr2, by omega⟩)
  · have hx := x hi
    have F0 := F
    obtain ⟨hB, fp, ftmr, fkst, fcd, fleft, fvx, ftr, -⟩ := F
    rcases barn_bump hw (by rw [hi]; exact M.b2) hB with h | h | h | h
    · unfold Going at h
      have hk := v1 h.1 hi
      right
      rcases ftr with ⟨n, tr1, tr2, tr3, tr4, tr5, sh, _⟩ | ⟨tr1, tr2, _⟩ | ⟨tr1, tr2, tr3, tr4, sh⟩
      · unfold Shift at sh
        have hv : 4 ≤ d.vx ∧ d.vx ≤ 16 := by rcases fvx with h | h <;> omega
        exact .late (by omega) (by omega) (fun e => by omega) (fun e => by omega) (fun _ e => by omega) (fun e => absurd tr1 e)
      · omega
      · unfold Shift at sh
        exact .late (by omega) (by omega) (fun e => by omega) (fun e => by omega) (fun e => absurd e tr1) (fun _ e => ⟨tr2, by omega⟩)
    · exact enter_knock hr hw F0 GG (by omega) (by omega) hi (by omega) (.inl (by omega)) h
    · omega
    · obtain ⟨h1, h2, h3, h4, h5⟩ := h
      have hv := free_speed h5 fvx
      have hv0 := v0 h1 hi
      have hc := hw.vx
      clear h5 fvx v0 v1
      rcases ftr with ⟨n, tr1, tr2, tr3, tr4, tr5, sh, _⟩ | ⟨tr1, _⟩ | ⟨tr1, _⟩
      · unfold Shift at sh
        have hdx : d.x = c.x - dx' ∧ d.idx = 2 := by omega
        clear sh
        by_cases h59 : 59 ≤ d.x
        · right
          refine .late (by omega) (by omega) (fun e => by omega) (fun e => by omega) (fun _ e => ?_) (fun e => absurd tr1 e)
          rcases hv with hv | hv <;> omega
        · refine enter_near hr hd (by omega) tr1 hdx.2 (by omega) (by omega) ?_ (by omega)
          rcases hv with hv | hv <;> omega
      · omega
      · omega

/-- In frame `t + 1` nothing has happened to a plane that will be too fast or too high. -/
theorem next_rush (hr : r ≤ 1) (M : Map barn) (hp : c.p = (t + 1) % 2) (hw : WF barn c) (hd : d.fx < 16)
    (F : Frame barn c i g d b dx') (GG : GeeseOK t c d g dx LB LF LB' LF')
    (ht : t ≤ 162) (ht2 : 156 ≤ t) (left : c.left = 10) (tmr : c.tmr = 0) (v2 : 16 ≤ c.vx)
    (far : (c.idx = 0 ∧ c.x = 0) ∨ (c.idx = 1 ∧ 2560 + c.fx + 1369 ≤ 37 * t + 16 * c.x) ∨
        (c.idx = 2 ∧ 48 ≤ c.x ∧ 5504 + c.fx + 1369 ≤ 37 * t + 16 * c.x))
    (why : 115 ≤ c.vx + t / 2 ∨ c.y ≤ 66 + 2 * (t - 156)) : Next r t d dx' LB' LF' := by
  have hfx := hw.fx
  have F0 := F
  obtain ⟨hB, fp, ftmr, fkst, fcd, fleft, fvx, ftr, -⟩ := F
  -- what follows if the frame passes without contact
  have calm : Steer c b.vx → b.tmr = 0 → b.left = 10 → Next r t d dx' LB' LF' := by
    intro h5 h2 h4
    have hv := free_speed h5 fvx
    have hv16 : 16 ≤ d.vx ∧ d.vx ≤ 37 := by rcases hv with hv | hv <;> omega
    rcases ftr with ⟨n, tr1, tr2, tr3, tr4, tr5, sh, hy⟩ | ⟨tr1, _⟩ | ⟨tr1, _⟩
    · have hy := hy tmr (by omega)
      have why' : 115 ≤ d.vx + (t + 1) / 2 ∨ d.y ≤ 66 + 2 * (t + 1 - 156) := by
        rcases hv with ⟨e, hv⟩ | hv
        · have := GG.low e; right; omega
        · rcases why with w | w
          · left; omega
          · right; omega
      clear hv why hy
      unfold Shift at sh
      rcases far with ⟨h, hx⟩ | ⟨h, hx⟩ | ⟨h, hx, hf⟩
      · rw [spawn1 M h] at sh
        right
        by_cases h163 : t + 1 ≤ 162
        · exact .rush h163 (by omega) (by omega) tr1 hv16.1 (by omega) why'
        · exact .late (by omega) (.inl ⟨by omega, by omega⟩) (fun e => ⟨by omega, tr1⟩) (fun e => by omega) (fun _ e => by omega)
            (fun e => absurd tr1 e)
      · rw [spawn2 M h] at sh
        right
        by_cases h163 : t + 1 ≤ 162
        · refine .rush h163 (by omega) (by omega) tr1 hv16.1 ?_ why'
          rcases sh with sh | sh
          · right; left; omega
          · right; right; omega
        · exact .late (by omega) (.inl ⟨by omega, by omega⟩) (fun e => ⟨by omega, tr1⟩) (fun e => by omega) (fun _ e => .inl hv16.1)
            (fun e => absurd tr1 e)
      · have hdx : d.x = c.x - dx' ∧ d.idx = 2 := by omega
        clear sh
        by_cases h48 : 48 ≤ d.x
        · by_cases h163 : t + 1 ≤ 162
          · right; exact .rush h163 (by omega) (by omega) tr1 hv16.1 (.inr (.inr ⟨hdx.2, h48, by omega⟩)) why'
          · by_cases h59 : 59 ≤ d.x
            · right
              exact .late (by omega) (.inl ⟨by omega, by omega⟩) (fun e => ⟨by omega, tr1⟩) (fun e => by omega) (fun _ e => .inl hv16.1)
                (fun e => absurd tr1 e)
            · exact enter_near hr hd (by omega) tr1 hdx.2 (by omega) (by omega) hv16.1 (by omega)
        · exact enter_past hr hd (by omega) (by omega) hdx.2 (by omega) (.inl ⟨tr1, .inl (by omega)⟩) (by omega)
    · omega
    · omega
  have hi : c.idx = 0 ∨ c.idx = 1 ∨ c.idx = 2 := by omega
  rcases hi with hi | hi | hi
  · rcases mill_bump hw (by rw [hi]; exact M.b0) hB with h | h | h
    · exact absurd tmr h.1
    · omega
    · exact calm h.2.2.2.2.2 h.2.2.1 (by omega)
  · rcases mill_bump hw (by rw [hi]; exact M.b1) hB with h | h | h
    · exact absurd tmr h.1
    · clear calm
      right
      rcases ftr with ⟨n, tr1, _⟩ | ⟨tr1, tr2, tr3, tr4, tr5, tr6⟩ | ⟨tr1, tr2, tr3, tr4, sh⟩
      · omega
      · exact .late (by omega) (by omega) (fun e => by omega) (fun e => by omega) (fun _ e => by omega) (fun _ e => by omega)
      · unfold Shift at sh
        exact .late (by omega) (by omega) (fun e => by omega) (fun e => by omega) (fun e => absurd e tr1) (fun _ e => by omega)
    · exact calm h.2.2.2.2.2 h.2.2.1 (by omega)
  · rcases barn_bump hw (by rw [hi]; exact M.b2) hB with h | h | h | h
    · exact absurd tmr h.1
    · exact enter_knock hr hw F0 GG (by omega) (by omega) hi (by omega) (.inl (by omega)) h
    · clear calm
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
      have hv := free_speed h8 fvx
      have hv34 : 34 ≤ d.vx := by
        rcases hv with ⟨e, hv⟩ | hv
        · have := GG.low e; omega
        · omega
      rcases ftr with ⟨n, tr1, tr2, tr3, tr4, tr5, sh, _⟩ | ⟨tr1, _⟩ | ⟨tr1, _⟩
      · unfold Shift at sh
        have hdx : d.x = c.x - dx' ∧ d.idx = 2 := by omega
        clear sh hv
        exact enter_past hr hd (by omega) (by omega) hdx.2 (by omega) (.inl ⟨tr1, .inr ⟨by omega, by omega, by omega⟩⟩) (by omega)
      · omega
      · omega
    · exact calm h.2.2.2.2 h.2.1 (by omega)
end
end Barn
