import Barn.First
import Barn.GeeseStep
/-!
# The tenth barn cannot be counted before movie frame 912

`Inv r t s`: state `s` after `t` frames of play is in one of the phases, and nothing has gone out of range.
-/
namespace Barn
set_option maxHeartbeats 1000000

theorem map_of (W : World) (F : Facts W) : Map W.isBarn :=
  ⟨F.open0, by simp [World.isBarn, F.mill1], F.barn2, F.noBarn3, F.barn4⟩

/-- The parts of a state that the core does not see. -/
def State.misc (s : State) : Bool × Bool × Nat × Nat × Nat × Nat × Nat :=
  (s.on, s.over, s.time, s.quiet, s.f, s.pa, s.wa)

theorem scroll_misc (W : World) (T : State) : (scroll W T).misc = T.misc ∧ (scroll W T).fin = T.fin := by
  have h : ∀ s : State, (if s.wide then { s with x0 := narrowX s.xb } else s).misc = s.misc ∧
      (if s.wide then { s with x0 := narrowX s.xb } else s).fin = s.fin := by
    intro s; split <;> exact ⟨rfl, rfl⟩
  have hs : ∀ s : State, (spawn W s).misc = s.misc ∧ (spawn W s).fin = s.fin := by
    intro s; unfold spawn; dsimp only; split <;> exact ⟨rfl, rfl⟩
  unfold scroll; dsimp only
  rw [(h _).1, (h _).2]
  split <;> split
  · rw [(hs _).1, (hs _).2]; exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · rw [(hs _).1, (hs _).2]; exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem animate_range (s : State) (b : Bool) : (animate s b).pa < 3 ∧ (animate s b).wa < 3 := by
  have h : ∀ x, (if 3 ≤ x then 0 else x) < 3 := by intro x; split <;> omega
  unfold animate; dsimp only
  exact ⟨h _, h _⟩

/-- What else happens in a frame of a live game. -/
theorem play_misc (W : World) (s : State) (i : Input) (h : Live W s) :
    let P := play W s i
    P.on = true ∧ P.over = false ∧ P.time = s.time + 1 ∧ P.quiet = s.quiet ∧ P.f = s.f ∧ P.pa < 3 ∧ P.wa < 3 ∧
      P.fin = (P.left == 0) ∧ P.wide = W.isBarn P.idx ∧ P.dx = cDx W.isBarn (core s) i.pad s.reg := by
  intro P
  have hb := buildings_eq W (pre W s i) i.leftA (core s) (speedX s.f s.vx i.button) h.fin h.left h.wide h.kst h.empty
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨dx, hdx, hb⟩ := hb
  have hp := post_eq W (pre W s i) _ dx ((i.up || s.tmr ≠ 0) || (i.down || s.tmr ≠ 0)) (i.up || s.tmr ≠ 0)
    (i.down || s.tmr ≠ 0) i.rightA hdx h.wide
  dsimp only at hp
  rw [← hb, ← play_eq W s i h, pre_reg] at hp
  obtain ⟨hc, hwide, hmx⟩ := hp
  have hleft : P.left = (cBump W.isBarn (core s) i.pad).left := by
    have := congrArg Core.left hc
    refine this.trans ?_
    show (bump _ _ _ _).left = (bump _ _ _ _).left
    rw [show speedX (core s).p (core s).vx i.pad.button = speedX s.f s.vx i.button from speedX_par ..]
    rfl
  generalize hB : buildings W (pre W s i) i.leftA = B at hb
  have hBm : B.misc = (pre W s i).misc ∧ B.fin = ((cBump W.isBarn (core s) i.pad).left == 0) := by
    rw [hb]
    refine ⟨rfl, ?_⟩
    show ((bump _ _ _ _).left == 0) = ((bump _ _ _ _).left == 0)
    rw [show speedX (core s).p (core s).vx i.pad.button = speedX s.f s.vx i.button from speedX_par ..]
    rfl
  have hpl := play_eq W s i h
  rw [hB] at hpl
  generalize hT : moveY (moveX (geeseHits B)
      ((i.up || s.tmr ≠ 0) || (i.down || s.tmr ≠ 0))) (i.up || s.tmr ≠ 0) (i.down || s.tmr ≠ 0) = T at hpl
  have hTm : T.misc = B.misc ∧ T.fin = B.fin := by
    obtain ⟨g1, g2, g3, hg⟩ := geeseHits_eq B
    rw [← hT, moveY_eq, moveX_eq, hg]; exact ⟨rfl, rfl⟩
  have hsc := scroll_misc W T
  have hlm : P.misc = (scroll W T).misc ∧ P.fin = (scroll W T).fin := by
    obtain ⟨gi, gf, e⟩ := launch_eq W (scroll W T) i.rightA
    show (play W s i).misc = _ ∧ (play W s i).fin = _
    rw [hpl, e]; exact ⟨rfl, rfl⟩
  have hm : P.misc = (pre W s i).misc := by rw [hlm.1, hsc.1, hTm.1, hBm.1]
  have hr := animate_range (moveGeese W { s with
    time := s.time + 1, vx := speedX s.f s.vx i.button, vy := speedY s.f s.vy ((i.up || s.tmr ≠ 0) || (i.down || s.tmr ≠ 0)) }) i.button
  simp only [State.misc, Prod.mk.injEq] at hm
  obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := hm
  refine ⟨m1.trans h.on, m2.trans h.over, m3, m4, m5, ?_, ?_, ?_, hwide, ?_⟩
  · rw [m6]; exact hr.1
  · rw [m7]; exact hr.2
  · rw [hlm.2, hsc.2, hTm.2, hBm.2, hleft]
  · refine hmx.trans ?_
    unfold cDx cE cVx cBump cHeld cUp cDown
    rw [show speedX (core s).p (core s).vx i.pad.button = speedX s.f s.vx i.button from speedX_par ..]
    rfl

/-- Everything we know after `t` frames of play. -/
structure Inv (W : World) (r t : Nat) (s : State) : Prop where
  live : Live W s
  wf : WF W.isBarn (core s)
  idx : s.idx < 64
  f : s.f = (t + 1) % 256
  time : s.time = t
  quiet : 255 * s.quiet + s.f ≤ t + 1
  pa : s.pa < 3
  wa : s.wa < 3
  dx : s.dx = 255 ∨ s.dx ≤ 3
  lanes : ∀ k, k = 1 ∨ k = 2 ∨ k = 3 → LaneOK s.y (s.fly k) (s.lane k)
  early : t < 56 → s.vx ≤ t / 2 + 4 ∧ ∀ k, k = 1 ∨ k = 2 ∨ k = 3 → s.fly k = false
  phase : Phase r t (core s) s.dx (fun a => ∀ k, k = 1 ∨ k = 2 ∨ k = 3 → LaneBack a (s.fly k) (s.lane k))
    (∀ k, k = 1 ∨ k = 2 ∨ k = 3 → LaneFar (s.fly k) (s.lane k))

theorem reg_true {s : State} (h : s.reg = true) :
    ∃ k, (k = 1 ∨ k = 2 ∨ k = 3) ∧ (s.lane k).hit = true ∧ (s.lane k).tmr = 0 := by
  unfold State.reg Lane.reg at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (h | h) | h
  · exact ⟨1, .inl rfl, h.2, h.1⟩
  · exact ⟨2, .inr (.inl rfl), h.2, h.1⟩
  · exact ⟨3, .inr (.inr rfl), h.2, h.1⟩

theorem reg_false {s : State} (h : ∀ k, k = 1 ∨ k = 2 ∨ k = 3 → (s.lane k).hit = true → (s.lane k).tmr ≠ 0) : s.reg = false := by
  cases e : s.reg
  · rfl
  · obtain ⟨k, hk, h1, h2⟩ := reg_true e; exact absurd h2 (h k hk h1)

theorem phase_left {r t dx : Nat} {c : Core} {LB : Nat → Prop} {LF : Prop} (hr : r ≤ 1) (P : Phase r t c dx LB LF) :
    r < c.left := by
  cases P <;> omega

/-- **One frame of play** keeps everything, unless barn number `10 - r` has been counted, in frame `911 - 83 r` or later. -/
theorem inv_step (W : World) (F : Facts W) (G : GooseFacts W) {r t : Nat} (hr : r ≤ 1) {s : State} (I : Inv W r t s)
    (ht : t < 2000) (i : Input) :
    ((draw W (play W s i)).left ≤ r ∧ 911 ≤ t + 1 + 83 * r) ∨ Inv W r (t + 1) (draw W (play W s i)) := by
  have hcp := core_play W s i I.live
  have hm := play_misc W s i I.live
  have hgp := geese_play W G s i I.live
  have hmap := map_of W F
  dsimp only at hm
  generalize hS : draw W (play W s i) = S at hcp hgp ⊢
  obtain ⟨dc, f1, f2, q, g1, g2, g3, hd⟩ := draw_eq W (play W s i)
  have hSm : S.on = true ∧ S.over = false ∧ S.time = s.time + 1 ∧ S.pa < 3 ∧ S.wa < 3 ∧ S.fin = (S.left == 0) ∧
      S.wide = W.isBarn S.idx ∧ S.dx = cDx W.isBarn (core s) i.pad s.reg ∧ S.f = (s.f + 1) % 256 := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hm
    rw [← hS, hd]; exact ⟨a1, a2, a3, a6, a7, a8, a9, a10, by show ((play W s i).f + 1) % 256 = _; rw [a5]⟩
  have hSq : S.quiet = if s.f = 255 then (if s.quiet = 255 then 128 else s.quiet + 1) else s.quiet := by
    rw [← hS]
    unfold draw; dsimp only
    simp only [hm.2.2.2.1, hm.2.2.2.2.1]
    split <;> rfl
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := hSm
  have T := touchOK W F (play W s i).pa (play W s i).wa hm.2.2.2.2.2.1 hm.2.2.2.2.2.2.1
  have hwf := step_wf W.isBarn hmap.b0 (core s) i.pad s.reg _ T I.wf I.live.left I.idx
  have hfr := step_frame W.isBarn hmap.b0 (core s) i.pad s.reg _ T I.wf I.live.left I.idx
  rw [← hcp] at hwf hfr
  have hp : (core s).p = (t + 1) % 2 := by show s.f % 2 = _; rw [I.f]; omega
  have hSvx : (core S).vx = S.vx := rfl
  -- the lanes of geese
  have hmv : ∀ k, k = 1 ∨ k = 2 ∨ k = 3 → LaneMove s.dx (s.fly k) (s.lane k) (play W s i).y (s.still W k) (S.lane k) := by
    intro k hk
    rw [(hgp k hk).1]
    exact lane_move W G k s.dx (s.fly k) (s.lane k) s.f1 s.f2 s.y _ _ (I.lanes k hk) I.dx
  have hok : ∀ k, k = 1 ∨ k = 2 ∨ k = 3 → LaneOK S.y (S.fly k) (S.lane k) := by
    intro k hk
    refine lane_ok (I.lanes k hk) (hmv k hk) (hgp k hk).2.1 ?_ (hgp k hk).2.2.2
    intro e1 e2
    have M := hmv k hk
    rcases M with ⟨hb, _⟩ | ⟨n, hb, hn, n0, n1, x0, x1, t0, t1, t2, copy, hit, st⟩ | ⟨_, _, x, _⟩ |
      ⟨hb, c0, x0, x1, hdx, x, x2, tmr, copy, hit, st⟩
    · rw [e1] at hb; cases hb
    · rw [e2] at st; cases st
    · exact x
    · rw [e2] at st; cases st
  have hfl : S.vx < 32 → ∀ k, k = 1 ∨ k = 2 ∨ k = 3 → S.fly k = s.still W k := fun h k hk => (hgp k hk).2.2.1 h
  have hnohit : ∀ k, k = 1 ∨ k = 2 ∨ k = 3 → s.fly k = false → (s.lane k).hit = true → (s.lane k).tmr ≠ 0 := by
    intro k hk hf e et
    have h1 := (I.lanes k hk).off hf
    have h2 := (I.lanes k hk).hit0 e et
    omega
  have GG : GeeseOK t (core s) (core S) s.reg s.dx
      (fun a => ∀ k, k = 1 ∨ k = 2 ∨ k = 3 → LaneBack a (s.fly k) (s.lane k))
      (∀ k, k = 1 ∨ k = 2 ∨ k = 3 → LaneFar (s.fly k) (s.lane k))
      (fun a => ∀ k, k = 1 ∨ k = 2 ∨ k = 3 → LaneBack a (S.fly k) (S.lane k))
      (∀ k, k = 1 ∨ k = 2 ∨ k = 3 → LaneFar (S.fly k) (S.lane k)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e
      obtain ⟨k, hk, h1, h2⟩ := reg_true e
      exact ((I.lanes k hk).hit0 h1 h2).1
    · intro h32
      exact reg_false fun k hk => hnohit k hk ((I.early (by omega)).2 k hk)
    · intro h; exact reg_false fun k hk => (h k hk).hit (by omega)
    · intro h; exact reg_false fun k hk e => by have := (h k hk).hit; rw [e] at this; cases this
    · intro h k hk
      have hb := hfl h k hk
      exact lane_back0 (hmv k hk) (by
        have M := hmv k hk
        exact ⟨(hok k hk).x, (hok k hk).tmr, (hok k hk).off, (hok k hk).copy, fun e e0 => by
          rcases M with ⟨_, _, _, hit, _⟩ | ⟨n, hb', hn, n0, n1, x0, x1, t0, t1, t2, copy, hit, _⟩ | ⟨_, _, _, hit, _⟩ |
            ⟨hb', c0, x0, x1, hdx, x, x2, tmr, copy, hit, _⟩
          · rw [hit] at e; cases e
          · have := (hok k hk).hit0 e e0
            rcases hit e with ⟨a, b⟩ | ⟨a, _⟩
            · have := t0 a b; omega
            · exact ⟨by omega, this.2⟩
          · rw [hit] at e; cases e
          · have := hit e; omega, (hok k hk).hit1⟩) hb
    · intro a a1 a2 hdx h hB k hk
      have M := hmv k hk
      rw [hdx] at M
      exact lane_back a1 (I.lanes k hk) (hB k hk) M (hfl h k hk)
    · intro hdx h hB k hk
      have M := hmv k hk
      rw [hdx] at M
      exact lane_far0 (I.lanes k hk) (hB k hk) M (hfl h k hk)
    · intro hdx h hB k hk
      exact lane_far hdx (hB k hk) (hmv k hk) (hfl h k hk)
  have hnext := next_phase hr hmap hp I.wf hwf.1.fx hfr GG I.phase
  rcases hnext with h | hph
  · exact .inl h
  right
  have hleft : r < S.left := phase_left hr hph
  have hdx3 : S.dx = 255 ∨ S.dx ≤ 3 := by
    rw [m8]
    rcases hfr.travel with ⟨n, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> omega
  have hq := I.quiet
  have hf := I.f
  have hq' : 255 * S.quiet + S.f ≤ t + 1 + 1 := by
    rw [hSq, m9]; split <;> (try split) <;> omega
  refine ⟨⟨m1, m2, by omega, ?_, ?_, by omega, m7, ?_, ?_⟩, hwf.1, hwf.2.1, by rw [m9]; omega, by rw [m3, I.time], hq', m4, m5, hdx3, hok, ?_, ?_⟩
  · rw [m3, I.time]; show t + 1 < 17986; omega
  · rw [m6]; simp; omega
  · intro e; have := hwf.1.kst e; show (core S).kst < 128; omega
  · -- nothing there, nothing touched
    intro e
    cases hh : S.hit
    · rfl
    · exfalso
      have hnb : W.isBarn S.idx = false := by simp [World.isBarn, e]
      have hh2 : (core S).hit = true := hh
      rw [hcp] at hh2
      have hidx : (cMove W.isBarn (core s) i.pad s.reg).idx = S.idx := (congrArg Core.idx hcp).symm
      have hh3 : ((cMove W.isBarn (core s) i.pad s.reg).hit || W.touch (play W s i).pa (play W s i).wa (cMove W.isBarn (core s) i.pad s.reg)) = true := hh2
      rw [Bool.or_eq_true] at hh3
      rcases hh3 with h1 | h1
      · have hmc := move_cases W.isBarn (core s) i.pad s.reg I.wf
        have hbf := bump_facts W.isBarn (core s) i.pad I.wf
        have hb1 : (cBump W.isBarn (core s) i.pad).hit = true ∧ (cMove W.isBarn (core s) i.pad s.reg).idx = (core s).idx := by
          rcases hmc with ⟨_, _, _, _, h2, h3⟩ | ⟨_, _, _, _, h3⟩ | ⟨_, _, _, _, h2, h3⟩
          · exact ⟨by rw [← h3]; exact h1, h2⟩
          · rw [h3] at h1; cases h1
          · exact ⟨by rw [← h3]; exact h1, h2⟩
        have hb2 : W.isBarn (core s).idx = true := by
          rcases hbf with ⟨_, _, _, _, _, _, e', _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, e', _⟩ | ⟨_, _, _, h3, _⟩ | ⟨_, h4, _, _, _, _, _, e', _⟩
          · rw [e'] at hb1; cases hb1.1
          · rw [e'] at hb1; cases hb1.1
          · exact h3
          · rw [e'] at hb1; exact (h4 hb1.1).2.1
        rw [← hb1.2, hidx, hnb] at hb2; cases hb2
      · unfold World.touch at h1
        rw [hidx, hnb] at h1
        simp [e] at h1
  · intro h56
    have he := I.early (by omega)
    have hreg : s.reg = false := reg_false fun k hk => hnohit k hk (he.2 k hk)
    have hv : S.vx ≤ (t + 1) / 2 + 4 := by
      rcases hfr.vx with ⟨h, _⟩ | ⟨_, h⟩
      · rw [hreg] at h; cases h
      · rw [← hSvx, h]
        have hvx : (core s).vx ≤ t / 2 + 4 := he.1
        have hsp := speedX_bounds (core s).p (core s).vx i.pad.button I.wf.vx
        rcases hfr.bump with ⟨_, _, _, _, _, _, _, h2, h1, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, h2, h1, _⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1, _⟩ | ⟨_, _, _, _, _, _, _, _, h1, _⟩
        · by_cases e : (core s).kst = 2
          · rw [h2 e]; omega
          · rw [h1 e]; omega
        · by_cases e : (cBump W.isBarn (core s) i.pad).kst = 2
          · rw [h2 e]; omega
          · rw [h1 e]; omega
        · rw [h1]; omega
        · rw [h1]; omega
    refine ⟨hv, fun k hk => ?_⟩
    rw [hfl (by omega) k hk]
    unfold State.still; rw [he.2 k hk]; rfl
  · rw [m8]; exact hph

end Barn
