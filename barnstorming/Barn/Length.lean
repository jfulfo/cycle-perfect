import Barn.Tail
import Barn.Main
/-!
# No movie of 833 frames or fewer finishes the game

`Base` is what stays true in every frame of play until the last barn has been counted, up to the end of the game's clock.
-/
namespace Barn
set_option maxHeartbeats 1000000

/-- What the bound on the input length assumes about the pictures and the map, beyond `Facts` and `GooseFacts`. -/
structure TailFacts (W : World) : Prop where
  /-- two columns of the windmill are solid from height 62 down -/
  solid : ∀ y x pa wa, 62 ≤ y → y ≤ 125 → 32 ≤ x → x ≤ 33 → pa < 3 → wa < 3 → W.mill y x pa wa = true
  /-- **the barn's front edge**: at x 58 it is not touched from height 118 down -/
  edge : ∀ y pa, W.barn y 58 pa = true → y ≤ 117
  /-- behind each of the first barns comes a windmill -/
  map : ∀ n, n ≤ 17 → W.isBarn n = true → W.kind (n + 1) = 3
  mill18 : W.kind 18 = 3

def World.isMill (W : World) (n : Nat) : Prop := n ≠ 0 ∧ W.kind n = 3

theorem World.isMill_barn {W : World} {n : Nat} (h : W.isMill n) : W.isBarn n = false := by simp [World.isBarn, h.2]

structure Base (W : World) (t : Nat) (s : State) : Prop where
  on : s.on = true
  over : s.over = false
  fin : s.fin = false
  left : s.left ≠ 0
  wide : s.wide = W.isBarn s.idx
  kst : s.tmr ≠ 0 → s.kst < 128
  empty : W.kind s.idx = 0 → s.hit = false
  wf : WF W.isBarn (core s)
  idx : s.idx < 64
  f : s.f = (t + 1) % 256
  time : s.time = t
  quiet : 255 * s.quiet + s.f ≤ t + 1
  pa : s.pa < 3
  wa : s.wa < 3
  dx : s.dx = 255 ∨ s.dx ≤ 3
  lanes : ∀ k, k = 1 ∨ k = 2 ∨ k = 3 → LaneOK s.y (s.fly k) (s.lane k)

theorem Base.live {W : World} {t : Nat} {s : State} (I : Base W t s) (ht : t < 17986) : Live W s :=
  ⟨I.on, I.over, by have := I.quiet; omega, by rw [I.time]; exact ht, I.fin, I.left, I.wide, I.kst, I.empty⟩

theorem Inv.base {W : World} {r t : Nat} {s : State} (I : Inv W r t s) : Base W t s :=
  ⟨I.live.on, I.live.over, I.live.fin, I.live.left, I.live.wide, I.live.kst, I.live.empty, I.wf, I.idx, I.f, I.time, I.quiet, I.pa,
    I.wa, I.dx, I.lanes⟩

theorem Base.reg {W : World} {t : Nat} {s : State} (I : Base W t s) (h : s.reg = true) : s.y ≤ 66 := by
  obtain ⟨k, hk, h1, h2⟩ := reg_true h
  exact ((I.lanes k hk).hit0 h1 h2).1

/-- **One frame of play**, all in one. -/
theorem base_step (W : World) (F : Facts W) (G : GooseFacts W) (TF : TailFacts W) {t : Nat} {s : State} (I : Base W t s)
    (ht : t < 17986) (i : Input) :
    ∃ (k : Core → Bool) (b : Bump) (dx : Nat),
      (∀ n, W.isMill n → W.isBarn n = false ∧ Solid k n ∧ n ≠ 0) ∧
      (∀ e : Core, k e = true → W.isBarn e.idx = true → e.x = 58 → e.y ≤ 117) ∧
      Frame W.isBarn (core s) i.pad s.reg (core (draw W (play W s i))) b dx ∧
      More W.isBarn (core s) i.pad k (core (draw W (play W s i))) b ∧
      WF W.isBarn (core (draw W (play W s i))) ∧
      ((draw W (play W s i)).left ≠ 0 → Base W (t + 1) (draw W (play W s i))) := by
  have hlv := I.live ht
  have hcp := core_play W s i hlv
  have hm := play_misc W s i hlv
  have hgp := geese_play W G s i hlv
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
    rw [hm.2.2.2.1, hm.2.2.2.2.1]
    split <;> rfl
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := hSm
  have T := touchOK W F (play W s i).pa (play W s i).wa hm.2.2.2.2.2.1 hm.2.2.2.2.2.2.1
  have hwf := step_wf W.isBarn hmap.b0 (core s) i.pad s.reg _ T I.wf hlv.left I.idx
  have hfr := step_frame W.isBarn hmap.b0 (core s) i.pad s.reg _ T I.wf hlv.left I.idx
  rw [← hcp] at hwf hfr
  have hp : (core s).p = (t + 1) % 2 := by show s.f % 2 = _; rw [I.f]; omega
  have hmo := step_more W.isBarn (core s) i.pad s.reg (W.touch (play W s i).pa (play W s i).wa) I.wf hlv.left
  rw [← hcp] at hmo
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
  refine ⟨W.touch (play W s i).pa (play W s i).wa, _, _, ?_, ?_, hfr, hmo, hwf.1, ?_⟩
  · intro n hn
    refine ⟨World.isMill_barn hn, ?_, hn.1⟩
    intro d h1 h2 h3 h4 h5
    unfold World.touch
    rw [h1, World.isMill_barn hn]
    simp [hn.1, hn.2, TF.solid _ _ _ _ h2 h3 h4 h5 hm.2.2.2.2.2.1 hm.2.2.2.2.2.2.1]
    omega
  · intro e h1 h2 h3
    unfold World.touch at h1
    rw [h2, h3] at h1
    simp only [ite_true, Bool.and_eq_true] at h1
    exact TF.edge _ _ h1.2
  intro hleft
  have hdx3 : S.dx = 255 ∨ S.dx ≤ 3 := by
    rw [m8]
    rcases hfr.travel with ⟨n, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> omega
  have hq := I.quiet
  have hf := I.f
  have hq' : 255 * S.quiet + S.f ≤ t + 1 + 1 := by
    rw [hSq, m9]; split <;> (try split) <;> omega
  refine ⟨m1, m2, ?_, hleft, m7, ?_, ?_, hwf.1, hwf.2.1, by rw [m9]; omega, by rw [m3, I.time], hq', m4, m5, hdx3, hok⟩
  · rw [m6]; simpa using hleft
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

/-! ### Up to the end of the movie -/

/-- How far the plane has come: at most 3 pixels a frame. -/
def Pos (t : Nat) (c : Core) : Prop := c.idx = 0 ∨ 160 * c.idx ≤ 3 * t + c.x + 1

theorem pos_step {barn : Nat → Bool} {c d : Core} {i : Pad} {g : Bool} {b : Bump} {dx t : Nat}
    (F : Frame barn c i g d b dx) (ht : t ≤ 830) (h : WF barn c) (H : Pos t c) : Pos (t + 1) d := by
  have := h.x
  unfold Pos at *
  rcases F.travel with ⟨n, _, h3, _, _, _, sh, _⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨_, _, _, _, sh⟩
  · rcases sh with ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩
    · omega
    · have : (c.idx + 1) % 64 = c.idx + 1 := by omega
      split at s3 <;> omega
  · omega
  · rcases sh with ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩
    · omega
    · have : (c.idx + 1) % 64 = c.idx + 1 := by omega
      split at s3 <;> omega

/-- The barn touched at x 58, and just now. -/
def Edge (barn : Nat → Bool) (c : Core) : Prop := c.hit = true → barn c.idx = true → c.x = 58 → c.cd = 0 → c.y ≤ 117

/-- After `n` frames of the movie; `sw`: the left switch and `key`: its key in frame `n - 1`. -/
inductive Early (W : World) (sw key : Nat → Bool) (n : Nat) (s : State) : Prop
  | asleep (on : s.on = false) (over : s.over = true) (fin : s.fin = false)
  | ready (hn : 2 ≤ n) (h : Fresh s)
  | playing (t : Nat) (hn : t + 2 ≤ n) (B : Base W t s) (pos : Pos t (core s)) (edge : Edge W.isBarn (core s))
      (h : Inv W 1 t s ∨ ∃ j, n = j + 1 ∧ Tail W.isBarn t (sw j) (key j) (core s))

/-- Frames in which nothing is played. -/
theorem fresh_wake (s : State) (i : Input) (h : Fresh s) : Fresh (wake s i) := by
  have hw : wake s i = { s with quiet := if i.up || i.down || i.button || i.other || s.tmr ≠ 0 then 0 else s.quiet } := by
    unfold wake; split <;> rfl
  rw [hw]
  exact ⟨h.on, h.over, h.fin, h.time, h.y, h.vy, h.vx, h.dx, h.fx, h.fy, h.x0, h.wide, h.idx, h.hit, h.tmr, h.fall, h.cd, h.left,
    h.gf, h.lane, h.pa, h.wa⟩

theorem base_wake {W : World} {t : Nat} {s : State} (i : Input) (B : Base W t s) :
    Base W t (wake s i) ∧ core (wake s i) = core s ∧ (∀ r, Inv W r t s → Inv W r t (wake s i)) := by
  have hw : wake s i = { s with quiet := if i.up || i.down || i.button || i.other || s.tmr ≠ 0 then 0 else s.quiet } := by
    unfold wake; split <;> rfl
  have hq := B.quiet
  have hq' : 255 * (if (i.up || i.down || i.button || i.other || s.tmr ≠ 0) = true then 0 else s.quiet) + s.f ≤ t + 1 := by
    split <;> omega
  rw [hw]
  refine ⟨⟨B.on, B.over, B.fin, B.left, B.wide, B.kst, B.empty, B.wf, B.idx, B.f, B.time, hq', B.pa, B.wa, B.dx, B.lanes⟩, rfl, ?_⟩
  intro r I
  have hl := I.live
  have h1 := hl.quiet
  refine ⟨⟨hl.on, hl.over, ?_, hl.time, hl.fin, hl.left, hl.wide, hl.kst, hl.empty⟩, I.wf, I.idx, I.f, I.time, hq', I.pa, I.wa, I.dx,
    I.lanes, I.early, I.phase⟩
  dsimp only; split <;> omega

/-- A frame of a game in progress is a frame of play. -/
theorem frame_on {W : World} {t : Nat} {s : State} (i : Input) (B : Base W t s) (ht : t ≤ 17986) (hr : i.reset = false) :
    frame W s i = draw W (play W (wake s i) i) := by
  obtain ⟨B', -, -⟩ := base_wake i B
  unfold frame
  rw [ite_eq_right (by rw [hr]; decide)]
  dsimp only
  rw [ite_eq_right, ite_eq_left B'.on]
  intro h
  rcases h with h | h
  · have := B'.quiet; omega
  · rw [B'.over] at h; cases h

theorem playing_step (W : World) (F : Facts W) (G : GooseFacts W) (TF : TailFacts W) (sw key : Nat → Bool)
    (hsw : ∀ j, sw (j + 1) = (sw j ^^ (key (j + 1) && !key j))) {n t : Nat} {s : State} (i : Input) (hi : i.leftA = sw n)
    (ht : t + 2 ≤ n) (hn : n ≤ 832) (B : Base W t s) (pos : Pos t (core s)) (edge : Edge W.isBarn (core s))
    (h : Inv W 1 t s ∨ ∃ j, n = j + 1 ∧ Tail W.isBarn t (sw j) (key j) (core s)) :
    Early W sw key (n + 1) (draw W (play W s i)) := by
  have hmap := map_of W F
  obtain ⟨k, b, dx, hmil, hk, hF, hM, hwf, hB⟩ := base_step W F G TF B (by omega) i
  have hp : (core s).p = (t + 1) % 2 := by show s.f % 2 = _; rw [B.f]; omega
  have hreg := B.reg
  have hpos := pos_step hF (by omega) B.wf pos
  have hedge : Edge W.isBarn (core (draw W (play W s i))) := by
    intro h1 h2 h3 h4
    exact hM.edge hk h1 h2 h3 h4 (noSink_of hwf (fun e => by rw [e, hmap.b0] at h2; cases h2) (fun e => by omega))
  have key' : ∀ T : Tail W.isBarn (t + 1) i.pad.leftA (key n) (core (draw W (play W s i))),
      Early W sw key (n + 1) (draw W (play W s i)) := by
    intro T
    have hl : (draw W (play W s i)).left = 1 := T.left
    refine .playing (t + 1) (by omega) (hB (by omega)) hpos hedge (.inr ⟨n, rfl, ?_⟩)
    have : i.pad.leftA = sw n := hi
    rw [← this]; exact T
  rcases h with I | ⟨j, hj, T⟩
  · rcases inv_step W F G (by decide) I (by omega) i with ⟨h1, h2⟩ | I'
    · refine key' (tail_start hmap I.wf hwf hF hM I.phase (by omega) hreg edge ?_ h1 h2 (key n))
      exact phase_left (by decide) I.phase
    · exact .playing (t + 1) (by omega) I'.base hpos hedge (.inl I')
  · refine key' (tail_step hmap.b2 B.wf hwf hF hM hp hreg ?_ (by omega) T)
    show i.leftA = _
    rw [hi, hj, hsw]

theorem early_run (W : World) (F : Facts W) (G : GooseFacts W) (TF : TailFacts W) (inp : Nat → Input) (key : Nat → Bool)
    (hsw : ∀ j, (inp (j + 1)).leftA = ((inp j).leftA ^^ (key (j + 1) && !key j)))
    (h0 : (inp 0).reset = false) (n : Nat) (hn : n ≤ 833) :
    Early W (fun j => (inp j).leftA) key n (run W inp n) ∧ (run W inp n).pa < 3 ∧ (run W inp n).wa < 3 := by
  refine ⟨?_, (at_run W F G (r := 0) (by decide) inp h0 n).2⟩
  induction n with
  | zero => exact .asleep rfl rfl rfl
  | succ n ih =>
    have ih := ih (by omega)
    have hpw := (at_run W F G (r := 0) (by decide) inp h0 n).2
    show Early W _ key (n + 1) (frame W (run W inp n) (inp n))
    have h1 : (inp n).reset = true → 1 ≤ n := by
      intro e
      rcases Nat.eq_zero_or_pos n with h | h
      · rw [h, h0] at e; cases e
      · exact h
    have hi : (inp n).leftA = (fun j => (inp j).leftA) n := rfl
    generalize run W inp n = s at ih hpw
    generalize inp n = i at h1 hi ⊢
    by_cases hres : i.reset = true
    · have : frame W s i = draw W (resetState s) := by unfold frame; rw [ite_eq_left hres]
      rw [this]
      exact .ready (by have := h1 hres; omega) (fresh_draw W G (fresh_reset hpw.1 hpw.2))
    · have hres : i.reset = false := by simpa using hres
      rcases ih with ⟨a, b, c⟩ | ⟨a, b⟩ | ⟨t, a, B, pos, edge, h⟩
      · have hw : (wake s i).on = false ∧ (wake s i).over = true ∧ (wake s i).fin = false := by
          unfold wake; split <;> exact ⟨a, b, c⟩
        have : frame W s i = draw W (wake s i) := by
          unfold frame; rw [ite_eq_right (by rw [hres]; decide)]; dsimp only; rw [ite_eq_left (.inr hw.2.1)]
        have hd := draw_on W (wake s i)
        rw [this]; exact .asleep (by rw [hd.1, hw.1]) (by rw [hd.2.2.1, hw.2.1]) (by rw [hd.2.1, hw.2.2])
      · have hf := fresh_wake s i b
        by_cases hq : 128 ≤ (wake s i).quiet ∨ (wake s i).over = true
        · have : frame W s i = draw W (wake s i) := by
            unfold frame; rw [ite_eq_right (by rw [hres]; decide)]; dsimp only; rw [ite_eq_left hq]
          rw [this]; exact .ready (by omega) (fresh_draw W G hf)
        · by_cases hb : i.button = true
          · have hq0 : (wake s i).quiet = 0 := by unfold wake; simp [hb]
            have h2 : frame W s i = draw W (play W { wake s i with on := true, f := 1 } i) := by
              unfold frame; rw [ite_eq_right (by rw [hres]; decide)]; dsimp only
              rw [ite_eq_right hq, ite_eq_right (by rw [hf.on]; decide), ite_eq_left hb]
            have h3 : { wake s i with on := true, f := 1 } = { wake s i with on := true, f := 1, quiet := 0 } := by
              generalize wake s i = w at hq0; cases w; simp at hq0; simp [hq0]
            rw [h2, h3]
            have I := inv_start W F 1 hf
            exact playing_step W F G TF _ key hsw i hi (by omega) (by omega) I.base (.inl hf.idx)
              (fun e => by have : (wake s i).hit = true := e; rw [hf.hit] at this; cases this) (.inl I)
          · have : frame W s i = draw W (wake s i) := by
              unfold frame; rw [ite_eq_right (by rw [hres]; decide)]; dsimp only
              rw [ite_eq_right hq, ite_eq_right (by rw [hf.on]; decide), ite_eq_right hb]
            rw [this]; exact .ready (by omega) (fresh_draw W G hf)
      · obtain ⟨B', hc, hI⟩ := base_wake i B
        rw [frame_on i B (by omega) hres]
        refine playing_step W F G TF _ key hsw i hi a (by omega) B' (by rw [hc]; exact pos) (by rw [hc]; exact edge) ?_
        rw [hc]; exact h.imp (hI 1) id

/-! ### After the end of the movie -/

theorem safe_nocount {barn : Nat → Bool} {mil : Nat → Prop} {L : Nat} {c : Core} (hL : 100 ≤ L) (hw : WF barn c)
    (hmil : ∀ n, mil n → barn n = false) (H : Safe barn mil L c) (h1 : c.tmr = 0) (h2 : barn c.idx = true) (h3 : c.cd ≤ 1)
    (h4 : 48 ≤ c.x) (h5 : L ≤ c.y) : False := by
  rcases H with ⟨_, H⟩ | ⟨H, _⟩ | ⟨_, _, _, H⟩
  · omega
  · rw [hmil _ H] at h2; cases h2
  · have := hw.fx; unfold Cool at H; omega

theorem buildings_fin (W : World) (X : State) (a : Bool) (h : X.fin = false) (h2 : (buildings W X a).fin = true) :
    X.tmr = 0 ∧ X.hit = true ∧ newKnock W { X with kst := 255 } a = false ∧ X.cd = 0 ∧ 48 ≤ X.xb ∧ X.left = 1 := by
  unfold buildings at h2
  by_cases h3 : X.tmr = 0
  · rw [ite_eq_right (c := X.tmr ≠ 0) (by simpa using h3)] at h2
    dsimp only at h2
    cases hk : newKnock W { X with kst := 255 } a
    · rw [hk] at h2; simp only [Bool.false_eq_true, ite_false] at h2
      cases hh : X.hit
      · rw [hh] at h2; simp only [Bool.false_eq_true, ite_false] at h2; rw [h] at h2; cases h2
      · rw [hh] at h2; simp only [ite_true] at h2
        unfold touchBarn at h2; dsimp only at h2
        split at h2
        · rename_i h4
          split at h2
          · rename_i h5
            simp only [h, Bool.false_or, beq_iff_eq] at h2
            exact ⟨h3, rfl, rfl, h4, h5.1, h2⟩
          · rw [h] at h2; cases h2
        · rw [h] at h2; cases h2
    · rw [hk] at h2; simp only [ite_true] at h2
      have : (X.fin) = true := h2
      rw [h] at this; cases this
  · rw [ite_eq_left (c := X.tmr ≠ 0) h3] at h2
    have : (X.fin) = true := h2
    rw [h] at this; cases this

/-- What the contact stage sees in the frame in which the clock runs out. -/
def overState (W : World) (s : State) : State :=
  let m := moveGeese W { s with over := true }
  { m with fall := m.fall - 1, cd := m.cd - 1 }

/-- The frame in which the game's clock runs out ends the game, but counts no barn. -/
theorem last_frame (W : World) (s : State) (i : Input) (ht : timeLimit ≤ s.time) (B : ∃ t, Base W t s) {mil : Nat → Prop} {L : Nat}
    (hL : L = barnLimit i.leftA) (hmil : ∀ n, mil n → W.isBarn n = false)
    (H : Safe W.isBarn mil L (core s) ∨ Pre (core s)) : (play W s i).fin = false ∧ (play W s i).over = true := by
  obtain ⟨t, B⟩ := B
  have hL2 : 100 ≤ L := by rw [hL]; unfold barnLimit; split <;> omega
  unfold play; dsimp only
  generalize hs1 : (if s.fin = true then s else if timeLimit ≤ s.time then { s with over := true }
    else { s with time := s.time + 1, vx := speedX s.f s.vx i.button,
                  vy := speedY s.f s.vy ((i.up || s.tmr ≠ 0) || (i.down || s.tmr ≠ 0)) }) = s1
  have hs2 : s1 = { s with over := true } := by
    rw [← hs1, B.fin]; simp only [Bool.false_eq_true, ite_false]; rw [ite_eq_left ht]
  subst hs2
  have hmg : (moveGeese W { s with over := true }).over = true := rfl
  rw [ite_eq_left hmg]
  change (launch W (scroll W (moveY (moveX (geeseHits (buildings W (overState W s) i.leftA)) ((i.up || s.tmr ≠ 0) || (i.down || s.tmr ≠ 0)))
      (i.up || s.tmr ≠ 0) (i.down || s.tmr ≠ 0))) i.rightA).fin = false ∧
    (launch W (scroll W (moveY (moveX (geeseHits (buildings W (overState W s) i.leftA)) ((i.up || s.tmr ≠ 0) || (i.down || s.tmr ≠ 0)))
      (i.up || s.tmr ≠ 0) (i.down || s.tmr ≠ 0))) i.rightA).over = true
  generalize hX : overState W s = X
  have hXf : X.fin = false := by rw [← hX]; exact B.fin
  have hXo : X.over = true := by rw [← hX]; rfl
  have e1 : X.tmr = s.tmr := by rw [← hX]; rfl
  have e2 : X.hit = s.hit := by rw [← hX]; rfl
  have e3 : X.cd = s.cd - 1 := by rw [← hX]; rfl
  have e4 : X.xb = s.xb := by rw [← hX]; rfl
  have e5 : X.left = s.left := by rw [← hX]; rfl
  have e6 : X.idx = s.idx := by rw [← hX]; rfl
  have e7 : X.wide = s.wide := by rw [← hX]; rfl
  have e8 : X.y = s.y := by rw [← hX]; rfl
  have e9 : X.x0 = s.x0 := by rw [← hX]; rfl
  have hbf : (buildings W X i.leftA).fin = false := by
    cases e : (buildings W X i.leftA).fin
    · rfl
    · exfalso
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := buildings_fin W X i.leftA hXf e
      have hw : ({ X with kst := 255 } : State).wide = W.isBarn ({ X with kst := 255 } : State).idx := by
        show X.wide = W.isBarn X.idx
        rw [e7, e6]; exact B.wide
      have he : W.kind ({ X with kst := 255 } : State).idx = 0 → ({ X with kst := 255 } : State).hit = false := by
        intro e
        have e : W.kind X.idx = 0 := e
        rw [e6] at e; exact e2.trans (B.empty e)
      have hn := newKnock_eq W { X with kst := 255 } i.leftA hw he (core s) e8.symm
        (by show (if s.wide then s.xb else s.x0) = (if X.wide then X.xb else X.x0); rw [e7, e4, e9]) e2.symm
      rw [b3] at hn
      have hk := noKnock _ (core s) i.leftA hn.symm (by show s.hit = true; rw [← e2]; exact b2)
      have hbn : W.isBarn s.idx = true := by
        have := hk.1
        rw [show ({ X with kst := 255 } : State).idx = s.idx from e6] at this; simpa using this
      have hx : (core s).x = s.xb := by show (if s.wide then s.xb else s.x0) = _; rw [B.wide, hbn]; rfl
      rcases H with H | H
      · exact safe_nocount hL2 B.wf hmil H (by show s.tmr = 0; omega) hbn (by show s.cd ≤ 1; omega) (by rw [hx]; omega)
          (by have := hk.2; rw [hx] at this; rw [hL]; omega)
      · have : 2 ≤ s.left := H.1
        omega
  generalize hB : buildings W X i.leftA = Y at hbf
  have hYo : Y.over = true := by
    have := buildings_misc W X i.leftA
    rw [hB] at this; simp only [State.misc, Prod.mk.injEq] at this
    rw [this.2.1]; exact hXo
  obtain ⟨g1, g2, g3, hg⟩ := geeseHits_eq Y
  constructor
  · obtain ⟨gi, gf, e⟩ := launch_eq W (scroll W (moveY (moveX (geeseHits Y) ((i.up || s.tmr ≠ 0) || (i.down || s.tmr ≠ 0)))
      (i.up || s.tmr ≠ 0) (i.down || s.tmr ≠ 0))) i.rightA
    rw [e]
    refine Eq.trans (scroll_misc W _).2 ?_
    rw [moveY_eq, moveX_eq, hg]; exact hbf
  · obtain ⟨gi, gf, e⟩ := launch_eq W (scroll W (moveY (moveX (geeseHits Y) ((i.up || s.tmr ≠ 0) || (i.down || s.tmr ≠ 0)))
      (i.up || s.tmr ≠ 0) (i.down || s.tmr ≠ 0))) i.rightA
    rw [e]
    have hm := (scroll_misc W (moveY (moveX (geeseHits Y) ((i.up || s.tmr ≠ 0) || (i.down || s.tmr ≠ 0)))
      (i.up || s.tmr ≠ 0) (i.down || s.tmr ≠ 0))).1
    simp only [State.misc, Prod.mk.injEq] at hm
    refine Eq.trans hm.2.1 ?_
    rw [moveY_eq, moveX_eq, hg]; exact hYo

/-- After the end of the movie, with the switch at `L`. -/
inductive Late (W : World) (L : Nat) (s : State) : Prop
  | dead (h : s.on = false ∨ s.over = true) (fin : s.fin = false)
  | go (t : Nat) (ht : t ≤ 17986) (B : Base W t s) (h : Safe W.isBarn W.isMill L (core s) ∨ Pre (core s))

theorem late_step (W : World) (F : Facts W) (G : GooseFacts W) (TF : TailFacts W) (i : Input) (hr : i.reset = false)
    (hu : i.up = false) (hd : i.down = false) (hb : i.button = false) {s : State} (H : Late W (barnLimit i.leftA) s) :
    Late W (barnLimit i.leftA) (frame W s i) := by
  have hmap := map_of W F
  have h18 : W.isMill 18 := ⟨by decide, TF.mill18⟩
  rcases H with ⟨h, fin⟩ | ⟨t, ht, B, h⟩
  · have hw : (wake s i).on = s.on ∧ (wake s i).over = s.over ∧ (wake s i).fin = s.fin := by
      unfold wake; split <;> exact ⟨rfl, rfl, rfl⟩
    have hd := draw_on W (wake s i)
    have : frame W s i = draw W (wake s i) := by
      unfold frame; rw [ite_eq_right (by rw [hr]; decide)]; dsimp only
      by_cases hq : 128 ≤ (wake s i).quiet ∨ (wake s i).over = true
      · rw [ite_eq_left hq]
      · have hon : s.on = false := by
          rcases h with h | h
          · exact h
          · exact absurd (.inr (by rw [hw.2.1]; exact h)) hq
        rw [ite_eq_right hq, ite_eq_right (by rw [hw.1, hon]; decide), ite_eq_right (by rw [hb]; decide)]
    rw [this]
    exact .dead (by rw [hd.1, hd.2.2.1, hw.1, hw.2.1]; exact h) (by rw [hd.2.1, hw.2.2]; exact fin)
  · obtain ⟨B', hc, -⟩ := base_wake i B
    rw [frame_on i B ht hr]
    rw [← hc] at h
    generalize wake s i = s at B' h
    have hdr := draw_on W (play W s i)
    by_cases hlt : t < 17986
    · obtain ⟨k, b, dx, hmil, hk, hF, hM, hwf, hB⟩ := base_step W F G TF B' hlt i
      rcases h with h | h
      · obtain ⟨h1, h2⟩ := safe_step B'.wf hwf hF hM hu hd hb rfl hmil h
        have h1 : (draw W (play W s i)).left = s.left := h1
        exact .go (t + 1) (by omega) (hB (by rw [h1]; exact B'.left)) (.inl h2)
      · obtain ⟨h1, h2⟩ := pre_step B'.wf hwf hF rfl (fun n hn hb => ⟨by omega, TF.map n hn hb⟩) hmap.b1 hmap.b0 (World.isMill_barn h18)
          h18 h
        exact .go (t + 1) (by omega) (hB h1) h2
    · have := last_frame W s i (by rw [B'.time]; show 17986 ≤ t; omega) ⟨t, B'⟩ rfl (fun n hn => World.isMill_barn hn) h
      exact .dead (.inr (by rw [hdr.2.2.1]; exact this.2)) (by rw [hdr.2.1]; exact this.1)

/-! ### The bound -/

theorem keys_after (m : Movie) (n : Nat) (h : m.length ≤ n) : m.keys n = {} := by
  unfold Movie.keys; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

/-- **No movie of 833 frames or fewer ever finishes the game**, however long one waits after its end.  Its one condition is that
Reset is not pressed in movie frame 0. -/
theorem length_bound (W : World) (F : Facts W) (G : GooseFacts W) (TF : TailFacts W) (m : Movie) (h0 : (m.keys 0).reset = false)
    (hm : m.length ≤ 833) (n : Nat) : ¬ Finished (run W m.input n) := by
  have hrun := fun n hn => (early_run W F G TF m.input (fun j => (m.keys j).togLeft) (fun j => rfl) h0 n hn).1
  have fin_of : ∀ {n s}, Early W (fun j => (m.input j).leftA) (fun j => (m.keys j).togLeft) n s → s.fin = false := by
    intro n s h
    rcases h with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h, _⟩
    · exact h
    · exact h.fin
    · exact h.fin
  by_cases hn : n ≤ 833
  · intro h; have := h.2; rw [fin_of (hrun n hn)] at this; cases this
  -- the switch stays where it is
  have hsw : ∀ j, (m.input (832 + j)).leftA = (m.input 832).leftA := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      show switchA (fun j => (m.keys j).togLeft) (832 + j + 1) = _
      have : switchA (fun j => (m.keys j).togLeft) (832 + j + 1) = ((m.input (832 + j)).leftA ^^
        ((m.keys (832 + j + 1)).togLeft && !(m.keys (832 + j)).togLeft)) := rfl
      rw [this, keys_after m _ (by omega), ih]; simp
  have hlate : ∀ j, Late W (barnLimit (m.input 832).leftA) (run W m.input (833 + j)) := by
    intro j
    induction j with
    | zero =>
      show Late W _ (run W m.input 833)
      rcases hrun 833 (Nat.le_refl _) with ⟨h1, _, h2⟩ | ⟨_, h⟩ | ⟨t, ht, B, pos, _, h⟩
      · exact .dead (.inl h1) h2
      · exact .dead (.inl h.on) h.fin
      · refine .go t (by omega) B ?_
        rcases h with I | ⟨j, hj, T⟩
        · right
          have hx := B.wf.x
          refine ⟨phase_left (by decide) I.phase, ?_⟩
          rcases pos with pos | pos <;> omega
        · left
          have hj : j = 832 := by omega
          subst hj
          refine tail_done B.wf F.barn2 ⟨by decide, ?_⟩ T
          exact TF.map 2 (by decide) F.barn2
    | succ j ih =>
      show Late W _ (frame W (run W m.input (833 + j)) (m.input (833 + j)))
      have hk := keys_after m (833 + j) (by omega)
      have hs : (m.input 832).leftA = (m.input (833 + j)).leftA := by rw [← hsw (j + 1)]; congr 2; omega
      rw [hs] at ih ⊢
      refine late_step W F G TF (m.input (833 + j)) ?_ ?_ ?_ ?_ ih
      all_goals (unfold Movie.input; dsimp only; rw [hk])
  intro h
  have h2 := h.2
  have hl := hlate (n - 833)
  rw [show 833 + (n - 833) = n by omega] at hl
  rcases hl with ⟨_, h3⟩ | ⟨_, _, B, _⟩
  · rw [h3] at h2; cases h2
  · rw [B.fin] at h2; cases h2

end Barn
