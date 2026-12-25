import Cart.Code.Frame
/-! # One whole frame, and what stays true from frame to frame -/
namespace Barn.Code
open Barn Mach Mos Atari Sym

variable {K : Nat → Nat} {P : MS → Prop} {S : Barn.State} {i : Input} {v w : Nat}

/-- The clock and the two speeds. -/
def timed (S : Barn.State) (i : Input) (held : Bool) : Barn.State :=
  if timeLimit ≤ S.time then { S with over := true } else { S with time := S.time + 1, vx := speedX S.f S.vx i.button, vy := speedY S.f S.vy held }

theorem play_rest (S : Barn.State) (i : Input) (hf : S.fin = false) :
    play cart S i = rest (timed S i ((i.up || decide (S.tmr ≠ 0)) || (i.down || decide (S.tmr ≠ 0)))) i
      (i.up || decide (S.tmr ≠ 0)) (i.down || decide (S.tmr ≠ 0)) := by
  have e : play cart S i = rest (if S.fin = true then S else timed S i ((i.up || decide (S.tmr ≠ 0)) || (i.down || decide (S.tmr ≠ 0)))) i
      (i.up || decide (S.tmr ≠ 0)) (i.down || decide (S.tmr ≠ 0)) := rfl
  rw [e, ite_eq_right (by rw [hf]; exact Bool.false_ne_true)]

/-- The logic of one frame, without the picture. -/
def prep (S : Barn.State) (i : Input) : Barn.State :=
  if i.reset = true then resetState S
  else if 128 ≤ (wake S i).quiet ∨ (wake S i).over = true then wake S i
  else if (wake S i).on = true then play cart (wake S i) i
  else if i.button = true then play cart { wake S i with on := true, f := 1 } i
  else wake S i

theorem frame_prep (S : Barn.State) (i : Input) : frame cart S i = draw cart (prep S i) := by
  unfold frame prep
  dsimp only
  repeat' split
  all_goals first | rfl | contradiction

theorem wake_same (S : Barn.State) (i : Input) : (wake S i).y = S.y ∧ (wake S i).kst = S.kst ∧ (wake S i).geese = S.geese ∧ (wake S i).fin = S.fin ∧
    (wake S i).tmr = S.tmr ∧ (wake S i).on = S.on ∧ (wake S i).over = S.over ∧ (wake S i).left = S.left := by
  unfold wake; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem play_step (hK : Shows i K) {s : MS} (hs : SRel rom (env K s.ram) (at' 0xF689) s) (hb : s.Bytes)
    (A : Abs s.ram S) (hv4 : Side v w s.ram) (hv : Stick v (i.up || decide (S.tmr ≠ 0)) (i.down || decide (S.tmr ≠ 0)))
    (F : Fit S) (hf : S.fin = false) (ho : S.over = false)
    (next : ∀ t, SRel rom (env K t.ram) (at' 0xF01B) t → t.Bytes → Abs t.ram (play cart S i) → Go K P t) : Then K P s := by
  have hl : w = bcd S.left := hv4.left.symm.trans (A.left ho)
  rw [play_rest S i hf] at next
  unfold timed at next
  refine tick_step hs hb A hv4 hf ho (fun ht t r b At vt => ?_) (fun ht t r b At vt => ?_)
  · rw [ite_eq_left (by omega)] at next
    exact (rest_step hK hv r b At vt ⟨F.of rfl rfl rfl, hf, hl⟩ next).go r rfl
  · rw [ite_eq_right (by omega)] at next
    refine (speed_step hK r b At vt fun t2 r2 b2 A2 v2 => ?_).go r rfl
    refine pass_go speed_pass rfl r2 b2 fun t3 r3 b3 a3 => ?_
    refine (climb_step hv r3 b3 (A2.congr fun i hi => a3 i (List.mem_cons_of_mem _ hi)) (v2.of (a3 4 (List.mem_cons_self ..)) (a3 0x53 (by decide)))
      fun t4 r4 b4 A4 v4 => ?_).go r3 rfl
    exact (rest_step hK hv r4 b4 A4 v4 ⟨F.of rfl rfl rfl, hf, hl⟩ next).go r4 rfl

/-- **The logic of one frame.** -/
theorem logic_step (hK : Shows i K) {s : MS} (hs : SRel rom (env K s.ram) (at' mark) s) (hb : s.Bytes) (A : Abs s.ram S) (F : Fit S) (hf : S.fin = false)
    (next : ∀ t, SRel rom (env K t.ram) (at' 0xF01B) t → t.Bytes → Abs t.ram (prep S i) → Go K P t) : Then K P s := by
  have W := wake_same S i
  refine closes_after (chips_holds K) key_pass (List.mem_singleton.mpr rfl) hs hb fun u hu t0 r0 b0 a0 => ?_
  cases List.mem_singleton.mp hu
  refine (wake_step hK r0 b0 (A.congr a0) fun t1 r1 b1 A1 st => ?_).go r0 rfl
  rw [← W.2.2.2.2.1] at st
  have F1 : Fit (wake S i) := F.of W.1 W.2.1 W.2.2.1
  have f1 := W.2.2.2.1.trans hf
  have wr : resetState (wake S i) = resetState S := by unfold wake; split <;> rfl
  unfold prep at next
  generalize wake S i = T at A1 st F1 f1 next wr
  have v1 : Side (t1.ram 4) (t1.ram 0x53) t1.ram := ⟨rfl, rfl⟩
  refine (reset_step hK r1 b1 A1 v1 (fun hr t2 r2 b2 A2 => ?_) (fun hr t2 r2 b2 A2 v2 => ?_)).go r1 rfl
  · rw [ite_eq_left hr] at next
    refine (clear_step r2 b2 A2 fun t3 r3 b3 A3 => next t3 r3 b3 ?_).go r2 rfl
    exact wr ▸ A3
  · rw [ite_eq_right (by rw [hr]; exact Bool.false_ne_true)] at next
    refine (start_step hK r2 b2 A2 v2 (fun h t3 r3 b3 A3 => next t3 r3 b3 ?_) (fun h h' t3 r3 b3 A3 v3 => ?_)).go r2 rfl
    · rcases h with h | ⟨h, h'⟩
      · rw [ite_eq_left h]; exact A3
      · rw [ite_eq_right (c := T.on = true) (by rw [h]; exact Bool.false_ne_true), h', ite_eq_right Bool.false_ne_true]
        split <;> exact A3
    · rw [ite_eq_right h] at next
      have ho : T.over = false := by
        cases hh : T.over with
        | false => rfl
        | true => exact absurd (.inr hh) h
      unfold begun at A3
      by_cases hon : T.on = true
      · rw [ite_eq_left hon] at A3 next
        exact (play_step hK r3 b3 A3 v3 st F1 f1 ho next).go r3 rfl
      · rw [ite_eq_right hon] at A3 next
        rw [ite_eq_left (h'.resolve_left hon)] at next
        exact (play_step hK r3 b3 A3 v3 st (F1.of rfl rfl rfl) f1 ho next).go r3 rfl

/-! ### What stays true -/

theorem rest_same (S : Barn.State) (up down a : Bool) :
    let R := launch cart (scroll cart (moveY (moveX (geeseHits S) (up || down)) up down)) a
    R.fin = S.fin ∧ R.on = S.on ∧ R.kst = S.kst ∧ (S.fin = false → 20 ≤ R.y ∧ R.y ≤ 125) ∧
      ∀ k, k = 1 ∨ k = 2 ∨ k = 3 → (S.fly k = true → R.fly k = true) ∧ (R.lane k).x = (gooseHit S.f2 (S.lane k)).1.x := by
  intro R
  have h1 : ∀ T : Barn.State, (launch cart T a).fin = T.fin ∧ (launch cart T a).on = T.on ∧ (launch cart T a).kst = T.kst ∧ (launch cart T a).y = T.y ∧
      ∀ k, (launch cart T a).lane k = T.lane k := by
    intro T; unfold launch; split <;> exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have h2 : ∀ T : Barn.State, (scroll cart T).fin = T.fin ∧ (scroll cart T).on = T.on ∧ (scroll cart T).kst = T.kst ∧ (scroll cart T).y = T.y := by
    intro T; rw [scroll_eq]; unfold slid spawn; dsimp only
    repeat' split
    all_goals exact ⟨rfl, rfl, rfl, rfl⟩
  have h3 : ∀ (T : Barn.State) (h : Bool), (moveX T h).fin = T.fin ∧ (moveX T h).on = T.on ∧ (moveX T h).kst = T.kst ∧ (moveX T h).geese = T.geese := by
    intro T h; unfold moveX; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have h4 : ∀ T : Barn.State, (moveY T up down).fin = T.fin ∧ (moveY T up down).on = T.on ∧ (moveY T up down).kst = T.kst ∧
      (moveY T up down).geese = T.geese ∧ (T.fin = false → 20 ≤ (moveY T up down).y ∧ (moveY T up down).y ≤ 125) := by
    intro T; rw [moveY_eq]
    split
    · rename_i h; exact ⟨rfl, rfl, rfl, rfl, fun h' => by rw [h] at h'; cases h'⟩
    · exact ⟨rfl, rfl, rfl, rfl, fun _ => by unfold levelled level; dsimp only; omega⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := h1 (scroll cart (moveY (moveX (geeseHits S) (up || down)) up down))
  obtain ⟨b1, b2, b3, b4⟩ := h2 (moveY (moveX (geeseHits S) (up || down)) up down)
  obtain ⟨d1, d2, d3, d4, d5⟩ := h4 (moveX (geeseHits S) (up || down))
  obtain ⟨c1, c2, c3, c4⟩ := h3 (geeseHits S) (up || down)
  refine ⟨a1.trans (b1.trans (d1.trans c1)), a2.trans (b2.trans (d2.trans c2)), a3.trans (b3.trans (d3.trans c3)), fun h => ?_, fun k hk => ?_⟩
  · show 20 ≤ (launch cart _ a).y ∧ (launch cart _ a).y ≤ 125
    rw [a4, b4]; exact d5 (c1.trans h)
  · have e := scroll_lanes cart (moveY (moveX (geeseHits S) (up || down)) up down) k
    have g := lane_congr (d4.trans c4) k
    refine ⟨fun h => (launch_fly cart _ a k).1 ?_, ?_⟩
    · rw [e.2, g.2]; exact h
    · show ((launch cart _ a).lane k).x = _
      rw [a5, e.1, g.1]
      rcases hk with rfl | rfl | rfl <;> rfl

theorem buildings_same (S : Barn.State) (a : Bool) (hk : S.kst < 128 → S.kst ≤ 2) :
    (buildings cart S a).on = S.on ∧ (buildings cart S a).geese = S.geese ∧ ((buildings cart S a).kst < 128 → (buildings cart S a).kst ≤ 2) := by
  have key : ∀ T : Barn.State, (T.kst < 128 → T.kst ≤ 2) → knockKind cart T ≤ 2 := by
    intro T h; unfold knockKind; repeat' split
    all_goals omega
  by_cases h : S.tmr ≠ 0 ∨ S.tmr = 0 ∧ newKnock cart S a = true
  · rw [buildings_new S a h, knocked_eq]
    refine ⟨?_, ?_, fun _ => ?_⟩
    · show (struck S).on = _; unfold struck; split <;> rfl
    · show (struck S).geese = _; unfold struck; split <;> rfl
    · show knockKind cart (tumble (struck S)) ≤ 2
      refine key _ ?_
      show (struck S).kst < 128 → (struck S).kst ≤ 2
      unfold struck; split
      · exact hk
      · intro h; exact absurd (show 255 < 128 from h) (by decide)
  · have h0 : S.tmr = 0 := by omega
    have hn : newKnock cart S a = false := by
      cases hh : newKnock cart S a with
      | false => rfl
      | true => exact absurd (.inr ⟨h0, hh⟩) h
    rw [buildings_old S a h0 hn]
    have : (passed S).on = S.on ∧ (passed S).geese = S.geese ∧ (passed S).kst = 255 := by
      unfold passed touchBarn; repeat' split
      all_goals exact ⟨rfl, rfl, rfl⟩
    exact ⟨this.1, this.2.1, fun h => by omega⟩

theorem rest_fit (F : Fit S) {up down : Bool} : (rest S i up down).on = S.on ∧ ((rest S i up down).fin = false → Fit (rest S i up down)) := by
  unfold rest
  have E : (between (moveGeese cart S) i.button).kst = S.kst ∧ (between (moveGeese cart S) i.button).on = S.on ∧
      (between (moveGeese cart S) i.button).geese = (moveGeese cart S).geese := by
    unfold between; split <;> exact ⟨rfl, rfl, rfl⟩
  generalize between (moveGeese cart S) i.button = T at E ⊢
  obtain ⟨E1, E2, E3⟩ := E
  have B := buildings_same T i.leftA (by rw [E1]; exact F.kst)
  generalize buildings cart T i.leftA = U at B ⊢
  obtain ⟨B1, B2, B3⟩ := B
  have R := rest_same U up down i.rightA
  dsimp only at R
  generalize launch cart (scroll cart (moveY (moveX (geeseHits U) (up || down)) up down)) i.rightA = V at R ⊢
  obtain ⟨R1, R2, R3, R4, R5⟩ := R
  refine ⟨R2.trans (B1.trans E2), fun hf => ⟨R4 (R1.symm.trans hf), by rw [R3]; exact B3, fun k hk => ?_⟩⟩
  obtain ⟨Q1, Q2⟩ := R5 k hk
  have g := lane_congr (B2.trans E3) k
  have m1 := moveGeese_lane cart S k hk
  have m2 := moveGeese_fly cart cart_goose S k hk
  cases hs : S.still cart k with
  | true => exact .inl (Q1 (by rw [g.2, m2, hs]))
  | false =>
    refine .inr ?_
    have hx : (U.lane k).x = 0 := by
      rw [g.1, m1]
      dsimp only
      cases hfl : S.fly k with
      | false => exact (F.geese k hk).resolve_left (by rw [hfl]; exact Bool.false_ne_true)
      | true =>
        unfold State.still at hs
        rw [hfl] at hs
        exact moved_off _ _ (by simpa using hs)
    rw [Q2]; unfold gooseHit
    split
    · rw [ite_eq_right (fun h => h hx)]; exact hx
    · split <;> exact hx

theorem draw_same (S : Barn.State) : (draw cart S).fin = S.fin ∧ (draw cart S).on = S.on ∧ (Fit S → Fit (draw cart S)) := by
  obtain ⟨dc, f1, f2, q, g1, g2, g3, hd⟩ := Barn.draw_eq cart S
  refine ⟨by rw [hd], by rw [hd], fun F => ⟨?_, by rw [hd]; exact F.kst, fun k hk => ?_⟩⟩
  · rw [hd]; have := F.y; dsimp only; split <;> omega
  · have : (draw cart S).fly k = S.fly k ∧ ((draw cart S).lane k).x = (S.lane k).x := by
      refine ⟨by rw [hd]; rfl, ?_⟩
      rcases hk with rfl | rfl | rfl <;> unfold draw <;> dsimp only <;> split <;> rfl
    rw [this.1, this.2]; exact F.geese k hk

/-- As long as the last barn has not been counted the state stays fit, and it can only be counted in play. -/
theorem frame_fit (F : Fit S) (hf : S.fin = false) :
    ((frame cart S i).fin = false → Fit (frame cart S i)) ∧ ((frame cart S i).fin = true → (frame cart S i).on = true) := by
  have W := wake_same S i
  have F1 : Fit (wake S i) := F.of W.1 W.2.1 W.2.2.1
  have f1 := W.2.2.2.1.trans hf
  have key : ((prep S i).fin = false → Fit (prep S i)) ∧ ((prep S i).fin = true → (prep S i).on = true) := by
    unfold prep
    generalize wake S i = T at F1 f1
    have pl : ∀ T : Barn.State, Fit T → T.fin = false → T.on = true → ((play cart T i).fin = false → Fit (play cart T i)) ∧ ((play cart T i).fin = true → (play cart T i).on = true) := by
      intro T FT hT hon
      rw [play_rest T i hT]
      have : Fit (timed T i ((i.up || decide (T.tmr ≠ 0)) || (i.down || decide (T.tmr ≠ 0)))) ∧
          (timed T i ((i.up || decide (T.tmr ≠ 0)) || (i.down || decide (T.tmr ≠ 0)))).on = T.on := by
        unfold timed; split <;> exact ⟨FT.of rfl rfl rfl, rfl⟩
      have := rest_fit (i := i) (up := i.up || decide (T.tmr ≠ 0)) (down := i.down || decide (T.tmr ≠ 0)) this.1 |>.imp (fun h => h.trans this.2) id
      exact ⟨this.2, fun _ => this.1.trans hon⟩
    split
    · refine ⟨fun _ => ⟨by show 20 ≤ 125 ∧ 125 ≤ 125; decide, fun _ => by show 0 ≤ 2; decide, fun k hk => .inr ?_⟩, fun h => ?_⟩
      · rcases hk with rfl | rfl | rfl <;> rfl
      · exact absurd (show false = true from h) Bool.false_ne_true
    · split
      · exact ⟨fun _ => F1, fun h => by rw [f1] at h; cases h⟩
      · split
        · exact pl T F1 f1 (by assumption)
        · split
          · exact pl { T with on := true, f := 1 } (F1.of rfl rfl rfl) f1 rfl
          · exact ⟨fun _ => F1, fun h => by rw [f1] at h; cases h⟩
  have D := draw_same (prep S i)
  rw [frame_prep, D.1, D.2.1]
  exact ⟨fun h => D.2.2 (key.1 h), key.2⟩

theorem power_fit : Fit powerOn :=
  ⟨by decide, fun _ => by show 0 ≤ 2; decide, fun k hk => .inr (by rcases hk with rfl | rfl | rfl <;> rfl)⟩

end Barn.Code
