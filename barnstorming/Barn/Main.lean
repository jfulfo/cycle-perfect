import Barn.Bound
/-!
# Bounds for every stream of inputs

The player may do anything in any frame: Reset, idle, start again.  The one condition is that Reset is not pressed in
movie frame 0, which BizHawk does not pass on to this game.
-/
namespace Barn

/-! ### Things that hold in all states -/

theorem buildings_misc (W : World) (s : State) (a : Bool) : (buildings W s a).misc = s.misc := by
  unfold buildings knocked touchBarn; dsimp only
  repeat' split
  all_goals rfl

theorem play_on (W : World) (s : State) (i : Input) :
    (play W s i).on = s.on ∧ (s.pa < 3 → s.wa < 3 → (play W s i).pa < 3 ∧ (play W s i).wa < 3) := by
  have stage : ∀ (s : State) (a ra u v h : Bool),
      (launch W (scroll W (moveY (moveX (geeseHits (buildings W s a)) h) u v)) ra).misc = s.misc := by
    intro s a ra u v h
    obtain ⟨gi, gf, e⟩ := launch_eq W (scroll W (moveY (moveX (geeseHits (buildings W s a)) h) u v)) ra
    rw [e]
    refine Eq.trans (show _ = (scroll W (moveY (moveX (geeseHits (buildings W s a)) h) u v)).misc from rfl) ?_
    rw [(scroll_misc W _).1]
    generalize hB : buildings W s a = B
    obtain ⟨g1, g2, g3, hg⟩ := geeseHits_eq B
    rw [moveY_eq, moveX_eq, hg]
    refine Eq.trans (show _ = B.misc from rfl) ?_
    rw [← hB, buildings_misc]
  unfold play; dsimp only
  generalize hs1 : (if s.fin = true then s else if timeLimit ≤ s.time then { s with over := true }
    else { s with time := s.time + 1, vx := speedX s.f s.vx i.button,
                  vy := speedY s.f s.vy ((i.up || s.tmr ≠ 0) || (i.down || s.tmr ≠ 0)) }) = s1
  have h1 : s1.on = s.on ∧ s1.pa = s.pa ∧ s1.wa = s.wa := by
    rw [← hs1]; split
    · exact ⟨rfl, rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl, rfl⟩
  have hm := stage { (if (moveGeese W s1).over then moveGeese W s1 else animate (moveGeese W s1) i.button) with
    fall := (if (moveGeese W s1).over then moveGeese W s1 else animate (moveGeese W s1) i.button).fall - 1,
    cd := (if (moveGeese W s1).over then moveGeese W s1 else animate (moveGeese W s1) i.button).cd - 1 }
    i.leftA i.rightA (i.up || s.tmr ≠ 0) (i.down || s.tmr ≠ 0) ((i.up || s.tmr ≠ 0) || (i.down || s.tmr ≠ 0))
  simp only [State.misc, Prod.mk.injEq] at hm
  obtain ⟨m1, -, -, -, -, m6, m7⟩ := hm
  refine ⟨m1.trans ?_, fun p1 p2 => ?_⟩
  · split
    · exact h1.1
    · exact h1.1
  · constructor
    · refine Nat.lt_of_le_of_lt (Nat.le_of_eq m6) ?_
      split
      · show s1.pa < 3; rw [h1.2.1]; exact p1
      · exact (animate_range _ _).1
    · refine Nat.lt_of_le_of_lt (Nat.le_of_eq m7) ?_
      split
      · show s1.wa < 3; rw [h1.2.2]; exact p2
      · exact (animate_range _ _).2

theorem draw_on (W : World) (s : State) : (draw W s).on = s.on ∧ (draw W s).fin = s.fin ∧ (draw W s).over = s.over ∧
    (draw W s).pa = s.pa ∧ (draw W s).wa = s.wa ∧ (draw W s).left = s.left := by
  obtain ⟨dc, f1, f2, q, g1, g2, g3, hd⟩ := draw_eq W s
  rw [hd]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Between Reset and the start of play -/

/-- As Reset leaves it. -/
structure Fresh (s : State) : Prop where
  on : s.on = false
  over : s.over = false
  fin : s.fin = false
  time : s.time = 0
  y : s.y = 125
  vy : s.vy = 0
  vx : s.vx = 0
  dx : s.dx = 0
  fx : s.fx = 0
  fy : s.fy = 0
  x0 : s.x0 = 0
  wide : s.wide = false
  idx : s.idx = 0
  hit : s.hit = false
  tmr : s.tmr = 0
  fall : s.fall = 0
  cd : s.cd = 0
  left : s.left = 10
  gf : s.gf = 0
  lane : ∀ k, (s.lane k).x = 0 ∧ (s.lane k).hit = false ∧ (s.lane k).tmr = 0 ∧ (s.lane k).copy = 0
  pa : s.pa < 3
  wa : s.wa < 3

theorem fresh_draw (W : World) (G : GooseFacts W) {s : State} (h : Fresh s) : Fresh (draw W s) := by
  have hc : contact W s = false := by unfold contact; rw [h.wide, h.idx]; simp
  have hl : ∀ k, (draw W s).lane k = drawLane W (if k = 1 then 1 else if k = 2 then 2 else 3) s.y s.pa (s.lane k) := by
    intro k; unfold draw State.lane; dsimp only
    split <;> split <;> try split
    all_goals rfl
  have hg : ∀ k c a, W.goose k s.y 0 c a s.pa = false := by
    intro k c a
    cases e : W.goose k s.y 0 c a s.pa
    · rfl
    · have := (G.contact _ _ _ _ _ _ e).2; omega
  have hln : ∀ k, ((draw W s).lane k).x = 0 ∧ ((draw W s).lane k).hit = false ∧ ((draw W s).lane k).tmr = 0 ∧
      ((draw W s).lane k).copy = 0 := by
    intro k
    obtain ⟨h1, h2, h3, h4⟩ := h.lane k
    rw [hl k]; unfold drawLane; dsimp only
    rw [h1, h2, hg]; exact ⟨rfl, rfl, h3, h4⟩
  obtain ⟨dc, f1, f2, q, g1, g2, g3, hd⟩ := draw_eq W s
  constructor
  case lane => exact hln
  all_goals rw [hd]
  case y => show (if s.fall = 0 ∧ s.vx < 10 ∧ s.y < 125 then s.y + 1 else s.y) = 125; rw [h.y]; simp
  case hit => show (s.hit || contact W s) = false; rw [h.hit, hc]; rfl
  all_goals first
    | exact h.on | exact h.over | exact h.fin | exact h.time | exact h.vy | exact h.vx | exact h.dx | exact h.fx | exact h.fy
    | exact h.x0 | exact h.wide | exact h.idx | exact h.tmr | exact h.fall | exact h.cd | exact h.left | exact h.gf | exact h.pa | exact h.wa

theorem fresh_reset {s : State} (h1 : s.pa < 3) (h2 : s.wa < 3) : Fresh (resetState s) := by
  constructor
  case pa => exact h1
  case wa => exact h2
  case lane => intro k; unfold State.lane; split <;> (try split) <;> exact ⟨rfl, rfl, rfl, rfl⟩
  all_goals rfl

/-- The state in which the button starts the game counts as "0 frames of play". -/
theorem inv_start (W : World) (F : Facts W) {s : State} (r : Nat) (h : Fresh s) :
    Inv W r 0 { s with on := true, f := 1, quiet := 0 } := by
  have hl := h.lane
  have hfly : ∀ k, State.fly { s with on := true, f := 1, quiet := 0 } k = false := by
    intro k; show flying s.gf (3 - k) = false; rw [h.gf]; simp [flying]
  have hc : core { s with on := true, f := 1, quiet := 0 } =
      { p := 1, y := 125, vy := 0, vx := 0, fx := 0, fy := 0, x := 0, idx := 0, hit := false, tmr := 0, kst := s.kst, fall := 0,
        cd := 0, left := 10 } := by
    unfold core; dsimp only
    rw [h.y, h.vy, h.vx, h.fx, h.fy, h.wide, h.idx, h.hit, h.tmr, h.fall, h.cd, h.left, h.x0]; rfl
  constructor
  case live =>
    constructor
    case wide => show s.wide = W.isBarn s.idx; rw [h.wide, h.idx, F.open0]
    case time => show s.time < 17986; rw [h.time]; decide
    case left => show s.left ≠ 0; rw [h.left]; decide
    case kst => intro e; exact absurd h.tmr e
    case empty => intro _; exact h.hit
    case on => rfl
    case quiet => show 0 < 128; decide
    case over => exact h.over
    case fin => exact h.fin
  case wf =>
    rw [hc]
    constructor <;> simp
  case idx => show s.idx < 64; rw [h.idx]; decide
  case f => rfl
  case time => exact h.time
  case quiet => show 255 * 0 + 1 ≤ 0 + 1; decide
  case pa => exact h.pa
  case wa => exact h.wa
  case dx => right; show s.dx ≤ 3; rw [h.dx]; decide
  case lanes =>
    intro k _
    rw [hfly k]
    obtain ⟨h1, h2, h3, h4⟩ := hl k
    refine ⟨?_, ?_, fun _ => h1, fun e => absurd h4 e, fun e => ?_, fun e => ?_⟩
    · show (s.lane k).x ≤ 162; omega
    · show (s.lane k).tmr ≤ 48; omega
    · have : (s.lane k).hit = true := e
      rw [h2] at this; cases this
    · have : (s.lane k).hit = true := e
      rw [h2] at this; cases this
  case early => intro _; exact ⟨by show s.vx ≤ _; rw [h.vx]; decide, fun k _ => hfly k⟩
  case phase =>
    rw [hc]
    exact .start (by omega) rfl rfl rfl rfl (Nat.zero_le _) (Nat.le_refl 0) (Nat.zero_le _)

/-! ### Every stream of inputs -/

/-- After `n` movie frames. -/
inductive At (W : World) (r n : Nat) (s : State) : Prop
  | asleep (on : s.on = false) (over : s.over = true) (fin : s.fin = false)
  | ready (hn : 2 ≤ n) (h : Fresh s)
  | playing (on : s.on = true) (t : Nat) (hn : t + 2 ≤ n) (h : 911 ≤ t + 83 * r ∨ Inv W r t s)

theorem at_run (W : World) (F : Facts W) (G : GooseFacts W) {r : Nat} (hr : r ≤ 1) (inp : Nat → Input)
    (h0 : (inp 0).reset = false) (n : Nat) :
    At W r n (run W inp n) ∧ (run W inp n).pa < 3 ∧ (run W inp n).wa < 3 := by
  induction n with
  | zero => exact ⟨.asleep rfl rfl rfl, (by decide : 0 < 3), (by decide : 0 < 3)⟩
  | succ n ih =>
    obtain ⟨ih, hpa, hwa⟩ := ih
    show At W r (n + 1) (frame W (run W inp n) (inp n)) ∧ (frame W (run W inp n) (inp n)).pa < 3 ∧
      (frame W (run W inp n) (inp n)).wa < 3
    have h1 : (inp n).reset = true → 1 ≤ n := by
      intro e
      rcases Nat.eq_zero_or_pos n with h | h
      · rw [h, h0] at e; cases e
      · exact h
    generalize run W inp n = s at ih hpa hwa
    generalize inp n = i at h1
    unfold frame
    by_cases hres : i.reset = true
    · rw [ite_eq_left hres]
      have := fresh_draw W G (fresh_reset hpa hwa)
      exact ⟨.ready (by have := h1 hres; omega) this, this.pa, this.wa⟩
    · rw [ite_eq_right hres]
      dsimp only
      have hw : wake s i = { s with quiet := if i.up || i.down || i.button || i.other || s.tmr ≠ 0 then 0 else s.quiet } := by
        unfold wake; split <;> rfl
      have hd := draw_on W (wake s i)
      have hwon : (wake s i).on = s.on ∧ (wake s i).pa = s.pa ∧ (wake s i).wa = s.wa ∧ (wake s i).over = s.over ∧
          (wake s i).fin = s.fin := by
        rw [hw]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      -- a frame in which nothing is played
      have rest : (s.on = true → False) ∨ (∃ t, t + 2 ≤ n ∧ 911 ≤ t + 83 * r) →
          At W r (n + 1) (draw W (wake s i)) ∧ (draw W (wake s i)).pa < 3 ∧ (draw W (wake s i)).wa < 3 := by
        intro hc
        refine ⟨?_, by rw [hd.2.2.2.1, hwon.2.1]; exact hpa, by rw [hd.2.2.2.2.1, hwon.2.2.1]; exact hwa⟩
        rcases ih with ⟨a, b, c⟩ | ⟨a, b⟩ | ⟨a, t, b, c⟩
        · exact .asleep (by rw [hd.1, hwon.1, a]) (by rw [hd.2.2.1, hwon.2.2.2.1, b]) (by rw [hd.2.1, hwon.2.2.2.2, c])
        · refine .ready (by omega) (fresh_draw W G ?_)
          rw [hw]; exact ⟨b.on, b.over, b.fin, b.time, b.y, b.vy, b.vx, b.dx, b.fx, b.fy, b.x0, b.wide, b.idx, b.hit, b.tmr,
            b.fall, b.cd, b.left, b.gf, b.lane, b.pa, b.wa⟩
        · rcases hc with hc | ⟨t', h1, h2⟩
          · exact absurd a hc
          · exact .playing (by rw [hd.1, hwon.1, a]) t' (by omega) (.inl h2)
      -- a frame of play
      have go : ∀ s' : State, s'.on = true → s'.pa < 3 → s'.wa < 3 →
          (∃ t, t + 2 ≤ n ∧ (911 ≤ t + 83 * r ∨ Inv W r t s')) →
          At W r (n + 1) (draw W (play W s' i)) ∧ (draw W (play W s' i)).pa < 3 ∧ (draw W (play W s' i)).wa < 3 := by
        intro s' hon hp1 hp2 ⟨t, ht, h⟩
        have hpl := play_on W s' i
        have hdr := draw_on W (play W s' i)
        have hr' := hpl.2 hp1 hp2
        refine ⟨.playing (by rw [hdr.1, hpl.1, hon]) (t + 1) (by omega) ?_, by rw [hdr.2.2.2.1]; exact hr'.1,
          by rw [hdr.2.2.2.2.1]; exact hr'.2⟩
        by_cases hlt : 911 ≤ t + 83 * r
        · left; omega
        · rcases h with h | h
          · exact absurd h hlt
          · exact (inv_step W F G hr h (by omega) i).imp (·.2) id
      by_cases hq : 128 ≤ (wake s i).quiet ∨ (wake s i).over = true
      · rw [ite_eq_left hq]
        apply rest
        rcases ih with ⟨a, b, c⟩ | ⟨a, b⟩ | ⟨a, t, b, c⟩
        · left; intro e; rw [a] at e; cases e
        · left; intro e; rw [b.on] at e; cases e
        · right
          rcases c with c | c
          · exact ⟨t, b, c⟩
          · exfalso
            rcases hq with hq | hq
            · have h1 := c.live.quiet
              rw [hw] at hq; dsimp only at hq; split at hq <;> omega
            · rw [hwon.2.2.2.1, c.live.over] at hq; cases hq
      · rw [ite_eq_right hq]
        by_cases hon : (wake s i).on = true
        · rw [ite_eq_left hon]
          refine go _ hon (by rw [hwon.2.1]; exact hpa) (by rw [hwon.2.2.1]; exact hwa) ?_
          rw [hwon.1] at hon
          rcases ih with ⟨a, b, c⟩ | ⟨a, b⟩ | ⟨a, t, b, c⟩
          · rw [a] at hon; cases hon
          · rw [b.on] at hon; cases hon
          · refine ⟨t, by omega, ?_⟩
            rcases c with c | c
            · exact .inl c
            · right
              rw [hw]
              have hl := c.live
              have hqq := c.quiet
              refine ⟨⟨hl.on, hl.over, ?_, hl.time, hl.fin, hl.left, hl.wide, hl.kst, hl.empty⟩, c.wf, c.idx, c.f, c.time, ?_, c.pa,
                c.wa, c.dx, c.lanes, c.early, c.phase⟩
              · dsimp only; have := hl.quiet; split <;> omega
              · dsimp only; split <;> omega
        · rw [ite_eq_right hon]
          rw [hwon.1] at hon
          by_cases hb : i.button = true
          · rw [ite_eq_left hb]
            rcases ih with ⟨a, b, c⟩ | ⟨a, b⟩ | ⟨a, t, b, c⟩
            · exfalso; apply hq; right; rw [hwon.2.2.2.1, b]
            · have hs : { wake s i with on := true, f := 1 } = { s with on := true, f := 1, quiet := 0 } := by
                rw [hw]; simp [hb]
              rw [hs]
              exact go _ rfl hpa hwa ⟨0, by omega, .inr (inv_start W F r b)⟩
            · exact absurd a hon
          · rw [ite_eq_right hb]
            exact rest (.inl hon)

/-- **Tenth barn.**  Whatever the player does, no game is finished before movie frame 912. -/
theorem finish_bound (W : World) (F : Facts W) (G : GooseFacts W) (inp : Nat → Input) (h0 : (inp 0).reset = false) (n : Nat)
    (h : FinishesAt W inp n) : 912 ≤ n := by
  have hr := (at_run W F G (r := 0) (by decide) inp h0 (n + 1)).1
  obtain ⟨⟨h1, h2⟩, -⟩ := h
  rcases hr with ⟨a, _, _⟩ | ⟨_, a⟩ | ⟨_, t, a, b | b⟩
  · rw [a] at h1; cases h1
  · rw [a.on] at h1; cases h1
  · omega
  · rw [b.live.fin] at h2; cases h2

/-- **Ninth barn.**  A state in play with at most one barn to go does not exist before movie frame 829 has been played. -/
theorem ninth_bound (W : World) (F : Facts W) (G : GooseFacts W) (inp : Nat → Input) (h0 : (inp 0).reset = false) (n : Nat)
    (h1 : (run W inp n).on = true) (h2 : (run W inp n).left ≤ 1) : 830 ≤ n := by
  rcases (at_run W F G (r := 1) (by decide) inp h0 n).1 with ⟨a, _, _⟩ | ⟨_, a⟩ | ⟨_, t, a, b | b⟩
  · rw [a] at h1; cases h1
  · rw [a.on] at h1; cases h1
  · omega
  · exfalso
    have : 1 < (run W inp n).left := phase_left (by decide) b.phase
    omega

end Barn
