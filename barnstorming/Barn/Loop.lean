import Barn.Phase
/-! # The loop: touch, knock, fly back -/
namespace Barn
set_option maxHeartbeats 2000000
section
variable {barn : Nat → Bool} {c d : Core} {i : Pad} {g : Bool} {b : Bump} {dx dx' : Nat} {r t : Nat}
  {LB LB' : Nat → Prop} {LF LF' : Prop}

/-- Leaving the first barn costs more than a loop. -/
theorem enter_past (_ : r ≤ 1) (hw : d.fx < 16) (left : r < d.left) (left10 : d.left ≤ 10) (idx : d.idx = 2) (x : 45 ≤ d.x)
    (far : (d.tmr = 0 ∧ (d.x ≤ 47 ∨ (16 ≤ d.vx ∧ d.x ≤ 56 ∧ 16 * d.x ≤ 15 * d.cd + 602 + d.fx))) ∨
            (d.tmr ≠ 0 ∧ d.kst ≤ 1 ∧ d.x ≤ 21 + d.tmr))
    (pay : 904 ≤ t + 1 + 83 * d.left) : Next r t d dx' LB' LF' := by
  right; exact .past left left10 (.inl ⟨idx, far, by omega⟩)

/-- A knock at the first barn. -/
theorem enter_knock (hr : r ≤ 1) (hw : WF barn c) (F : Frame barn c i g d b dx') (GG : GeeseOK t c d g dx LB LF LB' LF')
    (left : r < c.left) (left10 : c.left ≤ 10) (idx : c.idx = 2) (x : 48 ≤ c.x) (pay : 912 ≤ t + 83 * c.left ∨
      (911 ≤ t + 83 * c.left ∧ (t % 2 = 1 → 16 * c.x = 897 + c.fx → 912 ≤ t + 83 * c.left)))
    (h : c.tmr = 0 ∧ 12 ≤ c.x ∧ c.x ≤ 59 ∧ c.y < 121 ∧ b.tmr = 35 ∧ b.cd = c.cd - 1 ∧ b.left = c.left ∧
      ((b.kst = 2 ∧ 57 ≤ c.x ∧ b.vx = 0) ∨ (b.kst ≤ 1 ∧ c.x ≤ 56 ∧ b.vx = 4))) : Next r t d dx' LB' LF' := by
  obtain ⟨-, -, ftmr, fkst, fcd, fleft, fvx, ftr, -⟩ := F
  have hfx := hw.fx
  have hv : d.vx < 32 := by rcases fvx with h | h <;> omega
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  rcases ftr with ⟨n, tr1, _⟩ | ⟨tr1, tr2, tr3, tr4, tr5, tr6⟩ | ⟨tr1, tr2, tr3, tr4, sh⟩
  · omega
  · right
    refine .back (by omega) (by omega) t 1 (16 * c.x - 897 - c.fx) rfl (by omega) (by omega) (by omega) (by omega) (by omega) tr3
      (GG.back1 hv) (by omega) (by omega) ?_ (by have := hw.cd; omega)
    unfold Pay; rw [fleft, h7]; omega
  · unfold Shift at sh
    exact enter_past hr (by omega) (by omega) (by omega) (by omega) (by omega) (.inr ⟨tr1, tr2, by omega⟩) (by omega)

theorem next_wait (hr : r ≤ 1) (M : Map barn) (hw : WF barn c) (hd : d.fx < 16) (F : Frame barn c i g d b dx') (GG : GeeseOK t c d g dx LB LF LB' LF')
    (left : r < c.left) (left10 : c.left ≤ 10) (tmr : c.tmr = 0) (idx : c.idx = 2) (x : 57 ≤ c.x) (x2 : c.x ≤ 58) (v : 16 ≤ c.vx)
    (cd : 16 * c.x + 3 ≤ 15 * c.cd + c.fx) (u : Nat) (hu : 16 * c.x = u + 897 + c.fx) (pay : Pay c.left t u) :
    Next r t d dx' LB' LF' := by
  have hfx := hw.fx
  unfold Pay at pay
  rcases barn_bump hw (by rw [idx]; exact M.b2) F.bump with h | h | h | h
  · exact absurd tmr h.1
  · exact enter_knock hr hw F GG left left10 idx (by omega) (.inr ⟨pay.1, fun e1 e2 => pay.2 e1 (by omega)⟩) h
  · omega
  · obtain ⟨-, -, ftmr, fkst, fcd, fleft, fvx, ftr, -⟩ := F
    unfold Steer at h
    have hv : 16 ≤ d.vx := by rcases fvx with h | h <;> omega
    rcases ftr with ⟨n, tr1, tr2, tr3, tr4, tr5, sh, _⟩ | ⟨tr1, _⟩ | ⟨tr1, _⟩
    · unfold Shift at sh
      have h15 : 15 ≤ n := by omega
      have hdx : d.x = c.x - dx' ∧ d.idx = 2 := by omega
      clear sh fvx
      by_cases h57 : 57 ≤ d.x
      · right
        refine .wait (by omega) (by omega) tr1 hdx.2 h57 (by omega) hv (by omega) (16 * d.x - 897 - d.fx) (by omega) ?_
        unfold Pay; omega
      · exact enter_past hr hd (by omega) (by omega) hdx.2 (by omega) (.inl ⟨tr1, .inr ⟨hv, by omega, by omega⟩⟩) (by omega)
    · omega
    · omega

theorem next_near (hr : r ≤ 1) (M : Map barn) (hp : c.p = (t + 1) % 2) (hw : WF barn c) (hd : d.fx < 16) (F : Frame barn c i g d b dx')
    (GG : GeeseOK t c d g dx LB LF LB' LF')
    (left : r < c.left) (left10 : c.left ≤ 10) (tmr : c.tmr = 0) (idx : c.idx = 2) (x : 48 ≤ c.x) (x2 : c.x ≤ 58) (v : 16 ≤ c.vx)
    (pay : 911 + 83 ≤ t + 1 + 83 * c.left)
    (even : t % 2 = 0 → 911 + 83 ≤ t + 83 * c.left ∨ c.x ≤ 56 ∨ 897 + c.vx + c.fx < 16 * c.x)
    (later : c.left < 10 → c.cd = 0 ∧ (17 ≤ c.vx ∨ c.y ≤ 68 + 2 * (1 - c.p))) :
    Next r t d dx' LB' LF' := by
  have hfx := hw.fx
  rcases barn_bump hw (by rw [idx]; exact M.b2) F.bump with h | h | h | h
  · exact absurd tmr h.1
  · exact enter_knock hr hw F GG left left10 idx (by omega) (.inl (by omega)) h
  · obtain ⟨-, -, ftmr, fkst, fcd, fleft, fvx, ftr, -⟩ := F
    unfold Steer at h
    have hv : 16 ≤ d.vx ∧ d.vx ≤ 37 ∧ (t % 2 = 0 → d.vx ≤ c.vx) := by rcases fvx with h | h <;> omega
    by_cases hdl : d.left ≤ r
    · left; omega
    rcases ftr with ⟨n, tr1, tr2, tr3, tr4, tr5, sh, _⟩ | ⟨tr1, _⟩ | ⟨tr1, _⟩
    · unfold Shift at sh
      have hdx : d.x = c.x - dx' ∧ d.idx = 2 := by omega
      clear sh fvx
      by_cases h57 : 57 ≤ d.x
      · right
        refine .wait (by omega) (by omega) tr1 hdx.2 h57 (by omega) hv.1 (by omega) (16 * d.x - 897 - d.fx) (by omega) ?_
        unfold Pay
        refine ⟨by omega, fun e1 e2 => ?_⟩
        have := even (by omega); omega
      · exact enter_past hr hd (by omega) (by omega) hdx.2 (by omega) (.inl ⟨tr1, .inr ⟨hv.1, by omega, by omega⟩⟩) (by omega)
    · omega
    · omega
  · obtain ⟨-, fp, ftmr, fkst, fcd, fleft, fvx, ftr, -⟩ := F
    have hlow := GG.low
    unfold Steer at h
    have hv : 16 ≤ d.vx ∧ d.vx ≤ 37 := by rcases fvx with h | h <;> omega
    rcases ftr with ⟨n, tr1, tr2, tr3, tr4, tr5, sh, hy⟩ | ⟨tr1, _⟩ | ⟨tr1, _⟩
    · unfold Shift at sh
      have hdx : d.x = c.x - dx' ∧ d.idx = 2 := by omega
      have hy := hy tmr (by omega)
      have hl : d.left < 10 → d.cd = 0 ∧ (17 ≤ d.vx ∨ d.y ≤ 68 + 2 * (1 - d.p)) := by
        intro e
        obtain ⟨l1, l2⟩ := later (by omega)
        refine ⟨by omega, ?_⟩
        rcases fvx with ⟨e, h'⟩ | ⟨-, h'⟩
        · have := hlow e; omega
        · omega
      clear sh fvx later hlow hy
      by_cases h48 : 48 ≤ d.x
      · right
        exact .near (by omega) (by omega) tr1 hdx.2 h48 (by omega) hv.1 (by omega) (fun _ => by omega) hl
      · exact enter_past hr hd (by omega) (by omega) hdx.2 (by omega) (.inl ⟨tr1, .inl (by omega)⟩) (by omega)
    · omega
    · omega

theorem next_back (hw : WF barn c) (M : Map barn) (hd : d.fx < 16) (F : Frame barn c i g d b dx') (GG : GeeseOK t c d g dx LB LF LB' LF')
    (left : r < c.left) (left10 : c.left ≤ 10) (s a u : Nat) (ht : t = s + a) (a1 : 1 ≤ a) (a2 : a ≤ 35) (tmr : c.tmr + a = 36)
    (kst : c.kst = 2) (idx : c.idx = 2) (hdx : dx = 255) (lanes : LB a) (hu : u < 48)
    (x : 16 * c.x = u + 897 + c.fx + 16 * a) (pay : Pay c.left s u) (cda : c.cd + a ≤ 80) : Next r t d dx' LB' LF' := by
  have hfx := hw.fx
  have h : Going c b := by
    rcases barn_bump hw (by rw [idx]; exact M.b2) F.bump with h | h | h | h
    · exact h
    all_goals omega
  unfold Going at h
  obtain ⟨-, -, ftmr, fkst, fcd, fleft, fvx, ftr, -⟩ := F
  have hv : d.vx < 32 := by rcases fvx with h | h <;> omega
  have hl : d.left = c.left := by omega
  right
  by_cases h35 : a = 35
  · subst h35
    have hg := GG.quiet1 lanes
    have hv0 : d.vx = 0 := by
      rcases fvx with h | h
      · rw [hg] at h; exact absurd h.1 (by decide)
      · omega
    rcases ftr with ⟨n, tr1, tr2, tr3, tr4, tr5, sh, _⟩ | ⟨tr1, _⟩ | ⟨tr1, _⟩
    · unfold Shift at sh
      refine .fly (by omega) (by omega) s 0 u (by omega) tr1 (by omega) (by omega) hu (by omega) (by omega) ?_ (by rw [hl]; exact pay)
        (fun _ => ⟨GG.far1 hdx hv lanes, by omega⟩) (by omega) (.inl (by omega))
      show u + 897 + 560 + d.fx ≤ 16 * d.x + 0; omega
    · omega
    · omega
  · rcases ftr with ⟨n, tr1, _⟩ | ⟨tr1, tr2, tr3, tr4, tr5, tr6⟩ | ⟨tr1, tr2, _⟩
    · omega
    · exact .back (by omega) (by omega) s (a + 1) u (by omega) (by omega) (by omega) (by omega) tr2 (by omega) tr3
        (GG.back a a1 (by omega) hdx hv lanes) hu (by omega) (by rw [hl]; exact pay) (by omega)
    · omega

/-- Speed in the flight back. -/
theorem fly_speed (hp : c.p = (t + 1) % 2) (s m : Nat) (ht : t = s + 36 + m) (v1 : c.vx ≤ (s % 2 + m) / 2)
    (v2 : min 16 ((s % 2 + m) / 2) ≤ c.vx) (hg : g = true → 16 ≤ (s % 2 + m) / 2) (h : Steer c b.vx)
    (fvx : (g = true ∧ d.vx = 16) ∨ (g = false ∧ d.vx = b.vx)) :
    d.vx ≤ (s % 2 + m + 1) / 2 ∧ min 16 ((s % 2 + m + 1) / 2) ≤ d.vx ∧ d.vx ≤ 37 := by
  unfold Steer at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  rcases fvx with ⟨e, h⟩ | ⟨-, h⟩
  · have := hg e; omega
  · rw [h]
    have hq : (s % 2 + m + 1) / 2 = (s % 2 + m) / 2 + (1 - c.p) := by omega
    rw [hq]
    have hz : 1 - c.p ≤ 1 := by omega
    generalize (s % 2 + m) / 2 = q at *
    generalize 1 - c.p = z at *
    clear hp hq ht
    omega

/-- The speed is 17 or more on arrival, unless a goose has just been hit, high up. -/
theorem fly_speed3 (hp : c.p = (t + 1) % 2) (hdp : d.p = 1 - c.p) (q q' : Nat) (hq : q' = q + (1 - c.p))
    (v2 : min 16 q ≤ c.vx) (v3 : min 17 q ≤ c.vx ∨ c.y ≤ 68 + 2 * (1 - c.p)) (hlow : g = true → c.y ≤ 66) (h : Steer c b.vx)
    (fvx : (g = true ∧ d.vx = 16) ∨ (g = false ∧ d.vx = b.vx)) (hy : 10 ≤ d.vx → d.y ≤ c.y + 2) :
    min 17 q' ≤ d.vx ∨ d.y ≤ 68 + 2 * (1 - d.p) := by
  unfold Steer at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  rcases fvx with ⟨e, h⟩ | ⟨-, h⟩
  · have := hlow e; omega
  · by_cases h17 : min 17 q' ≤ d.vx
    · exact .inl h17
    · right
      have hpp : c.p = 0 ∨ c.p = 1 := by omega
      clear hp
      rcases hpp with hpp | hpp <;> rw [hpp] at hq hdp v3 h2 h3 h4 <;> omega

/-- The barn is reached: what that is worth.  `q` is the greatest possible speed, `w` the way covered. -/
theorem fly_near {s m u q w L fx vx X : Nat} (hu : u < 48) (hw : w = prog (s % 2) m) (hq : q = (s % 2 + m) / 2)
    (hv : vx ≤ q) (hx : u + 897 + 560 + fx ≤ 16 * X + w) (hX : X ≤ 58) (h60 : m < 60) (pay : Pay L s u) :
    911 + 83 ≤ s + 36 + m + 1 + 83 * L ∧
      ((s + 36 + m) % 2 = 0 → 911 + 83 ≤ s + 36 + m + 83 * L ∨ 897 + vx + fx < 16 * X) ∧ 45 ≤ m := by
  have hlf := loop_facts (s % 2) (by omega) u hu m h60 (by omega)
  obtain ⟨p1, p2⟩ := pay
  have hluck : lucky (s % 2) u + 911 ≤ s + 83 * L ∧ lucky (s % 2) u ≤ 1 := by
    unfold lucky; split
    · have := p2 (by omega) (by omega); omega
    · omega
  generalize lucky (s % 2) u = z at hlf hluck
  rw [← hw, ← hq] at hlf
  obtain ⟨h1, h2⟩ := hlf
  refine ⟨by omega, fun e => ?_, by omega⟩
  rcases h2 (by omega) with h | h
  · left; omega
  · right; omega

theorem next_fly (hr : r ≤ 1) (M : Map barn) (hp : c.p = (t + 1) % 2) (hw : WF barn c) (hd : d.fx < 16) (F : Frame barn c i g d b dx')
    (GG : GeeseOK t c d g dx LB LF LB' LF')
    (left : r < c.left) (left10 : c.left ≤ 10) (s m u : Nat) (ht : t = s + 36 + m) (tmr : c.tmr = 0) (idx : c.idx = 2) (x0 : 59 ≤ c.x)
    (hu : u < 48) (v1 : c.vx ≤ (s % 2 + m) / 2) (v2 : min 16 ((s % 2 + m) / 2) ≤ c.vx)
    (x : u + 897 + 560 + c.fx ≤ 16 * c.x + prog (s % 2) m) (pay : Pay c.left s u)
    (lanes : (s % 2 + m) / 2 ≤ 15 → LF ∧ dx ≤ 1) (cdm : c.cd + 36 + m ≤ 80 ∨ c.cd = 0)
    (v3 : min 17 ((s % 2 + m) / 2) ≤ c.vx ∨ c.y ≤ 68 + 2 * (1 - c.p)) : Next r t d dx' LB' LF' := by
  have hfx := hw.fx
  have pay0 := pay
  unfold Pay at pay
  rcases barn_bump hw (by rw [idx]; exact M.b2) F.bump with h | h | h | h
  · exact absurd tmr h.1
  · exact enter_knock hr hw F GG left left10 idx (by omega) (.inl (by omega)) h
  · omega
  · obtain ⟨-, fp, ftmr, fkst, fcd, fleft, fvx, ftr, -⟩ := F
    have hlow := GG.low
    have hcd : d.cd + 36 + (m + 1) ≤ 80 ∨ d.cd = 0 := by rw [fcd, h.2.2.1]; clear h fvx v3 hlow GG v1 v2 lanes; omega
    have hv3 := fun hy => fly_speed3 (d := d) (g := g) hp fp ((s % 2 + m) / 2) ((s % 2 + (m + 1)) / 2) (by omega) v2 v3 hlow h.2.2.2.2 fvx hy
    clear v3 hlow cdm fp
    unfold Steer at h
    have hg : g = true → 16 ≤ (s % 2 + m) / 2 := by
      intro e
      by_cases h15 : (s % 2 + m) / 2 ≤ 15
      · have := GG.quiet2 (lanes h15).1; rw [e] at this; cases this
      · omega
    have hv := fly_speed hp s m ht v1 v2 hg h.2.2.2.2 fvx
    have hl : d.left = c.left := by rw [fleft]; exact h.2.2.2.1
    have ht0 : d.tmr = 0 := by rw [ftmr]; exact h.2.1
    have hpr : prog (s % 2) (m + 1) = prog (s % 2) m + (s % 2 + m + 1) / 2 := rfl
    clear h hg v1 v2 fvx fcd fleft hw pay
    rcases ftr with ⟨n, tr1, tr2, tr3, tr4, tr5, sh, tr6⟩ | ⟨tr1, _⟩ | ⟨tr1, _⟩
    · have hv3 := hv3 (fun h => by have := tr6 tmr h; omega)
      clear tr6
      obtain ⟨hv1, hv2, hv37⟩ := hv
      have hdx : d.x + dx' = c.x ∧ d.idx = 2 := by unfold Shift at sh; clear pay0 lanes hv2 hv1 hpr hcd hv3; omega
      obtain ⟨hdx, hdi⟩ := hdx
      clear sh tr4
      right
      have hx : u + 897 + 560 + d.fx ≤ 16 * d.x + prog (s % 2) (m + 1) := by clear lanes hv2 hp hcd hv3; omega
      by_cases h59 : 59 ≤ d.x
      · refine .fly (by omega) (by omega) s (m + 1) u (by omega) tr1 hdi h59 hu hv1 hv2 hx (by rw [hl]; exact pay0) ?_ hcd hv3
        intro h15
        have := lanes (by omega)
        exact ⟨GG.far this.2 (by clear hcd hv3; omega) this.1, by clear hcd hv3; omega⟩
      · by_cases h60 : m + 1 < 60
        · obtain ⟨g1, g2, g3⟩ := fly_near hu rfl rfl hv1 hx (by omega) h60 pay0
          refine .near (by omega) (by omega) tr1 hdi (by omega) (by omega) (by omega) (by rw [hl]; omega) (fun e => ?_) (fun _ => ⟨by omega, by omega⟩)
          rcases g2 (by omega) with h | h
          · left; rw [hl]; omega
          · right; right; exact h
        · have := pay0.1
          exact .near (by omega) (by omega) tr1 hdi (by omega) (by omega) (by omega) (by omega) (fun e => by left; omega) (fun _ => ⟨by omega, by omega⟩)
    · omega
    · omega
end
end Barn
