import Cart.Code.Boot
import Barn.GeeseStep
/-! # One whole frame: the machine code does what `frame` says -/
namespace Barn.Code
open Barn Mach Mos Atari Sym

variable {K : Nat → Nat} {P : MS → Prop} {S : Barn.State} {i : Input} {v w : Nat}

/-! ### The stages put together -/

theorem lane_eta (g : Lane) (b : Bool) (dx f1 : Nat) :
    ({ (if b = true then moveLane cart dx g else (g, false)).1 with anim := f1 } : Lane) =
      { (if b = true then (moveLane cart dx g).1 else g) with anim := f1 } := by cases b <;> rfl

/-- The geese, in the order of the code. -/
theorem flies_eq (S : Barn.State) : moveGeese cart S = pose (fliesOn S) := by
  unfold moveGeese pose fliesOn lane1 lane2 lane3
  rw [Nat.div_div_eq_div_mul]
  by_cases h1 : S.gf % 2 = 1 <;> by_cases h2 : S.gf / 2 % 2 = 1 <;> by_cases h3 : S.gf / (2 * 2) % 2 = 1 <;>
    simp only [Nat.reduceMul] at h3 <;> simp only [Nat.reduceMul, h1, h2, h3, reduceIte, Bool.false_eq_true]

theorem spin_eq (S : Barn.State) (b : Bool) (hp : S.pa < 3) (hw : S.wa < 3) : turn (spin S b) = animate S b := by
  unfold turn spin animate
  dsimp only
  congr 1
  · repeat' split
    all_goals first | rfl | omega
  · repeat' split
    all_goals first | rfl | omega

/-- Everything between the geese and the buildings. -/
def between (S : Barn.State) (b : Bool) : Barn.State := countDown (if S.over = true then S else animate S b)

theorem pose_between (S : Barn.State) (b : Bool) (hp : S.pa < 3) (hw : S.wa < 3) :
    pose (countDown (if S.over = true then S else turn (spin S b))) = between (pose S) b := by
  unfold between
  rw [spin_eq _ _ hp hw]
  show _ = countDown (if S.over = true then pose S else animate (pose S) b)
  split <;> rfl

/-- What has to be known about the state for a frame of play: the plane is between its limits, a lane that is not flying is at 0. -/
structure Fit (S : Barn.State) : Prop where
  y : 20 ≤ S.y ∧ S.y ≤ 125
  kst : S.kst < 128 → S.kst ≤ 2
  geese : ∀ k, k = 1 ∨ k = 2 ∨ k = 3 → S.fly k = true ∨ (S.lane k).x = 0

theorem Fit.g1 (F : Fit S) : S.gf / 4 % 2 = 1 ∨ S.g1.x = 0 := by simpa [State.fly, flying, State.lane] using F.geese 1 (.inl rfl)
theorem Fit.g2 (F : Fit S) : S.gf / 2 % 2 = 1 ∨ S.g2.x = 0 := by simpa [State.fly, flying, State.lane] using F.geese 2 (.inr (.inl rfl))
theorem Fit.g3 (F : Fit S) : S.gf % 2 = 1 ∨ S.g3.x = 0 := by simpa [State.fly, flying, State.lane] using F.geese 3 (.inr (.inr rfl))
theorem Fit.of {T : Barn.State} (F : Fit S) (h1 : T.y = S.y) (h2 : T.kst = S.kst) (h3 : T.geese = S.geese) : Fit T :=
  ⟨by rw [h1]; exact F.y, by rw [h2]; exact F.kst, fun k hk => by rw [(lane_congr h3 k).1, (lane_congr h3 k).2]; exact F.geese k hk⟩

theorem moved_x (dx : Nat) (g : Lane) : (moveLane cart dx g).1.x ≤ 160 := by
  have := cart_goose.next g.copy
  by_cases h : flown dx g ≠ 0 ∧ flown dx g < 161
  · rw [move_on h]; dsimp only; omega
  · by_cases hc : g.copy = 0
    · rw [move_off h hc]; exact Nat.zero_le _
    · rw [move_copy h hc]; exact this.2

theorem moved_off (dx : Nat) (g : Lane) (h : (moveLane cart dx g).2 = true) : (moveLane cart dx g).1.x = 0 := by
  by_cases h1 : flown dx g ≠ 0 ∧ flown dx g < 161
  · rw [move_on h1] at h; cases h
  · by_cases hc : g.copy = 0
    · rw [move_off h1 hc]
    · rw [move_copy h1 hc] at h; cases h

theorem geese_x (F : Fit S) : (moveGeese cart S).g1.x ≤ 160 ∧ (moveGeese cart S).g2.x ≤ 160 ∧ (moveGeese cart S).g3.x ≤ 160 := by
  unfold moveGeese
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · split
    · exact moved_x _ _
    · rcases F.g1 with h | h
      · contradiction
      · dsimp only; omega
  · split
    · exact moved_x _ _
    · rcases F.g2 with h | h
      · contradiction
      · dsimp only; omega
  · split
    · exact moved_x _ _
    · rcases F.g3 with h | h
      · contradiction
      · dsimp only; omega

/-- From the geese to the end of the logic. -/
def rest (S : Barn.State) (i : Input) (up down : Bool) : Barn.State :=
  launch cart (scroll cart (moveY (moveX (geeseHits (buildings cart (between (moveGeese cart S) i.button) i.leftA)) (up || down)) up down)) i.rightA

theorem buildings_new (S : Barn.State) (a : Bool) (h : S.tmr ≠ 0 ∨ S.tmr = 0 ∧ newKnock cart S a = true) :
    buildings cart S a = knocked cart (struck S) := by
  rcases h with h | ⟨h, hn⟩
  · rw [show struck S = { S with tmr := S.tmr - 1 } from ite_eq_left h]
    exact ite_eq_left h
  · rw [show struck S = { S with kst := 255, fall := 70, tmr := 35 } from ite_eq_right (fun hh => hh h)]
    exact (ite_eq_right (fun hh => hh h)).trans (ite_eq_left (show newKnock cart { S with kst := 255 } a = true from hn))
theorem buildings_old (S : Barn.State) (a : Bool) (h : S.tmr = 0) (hn : newKnock cart S a = false) : buildings cart S a = passed S :=
  (ite_eq_right (fun hh => hh h)).trans
    (ite_eq_right (show ¬ newKnock cart { S with kst := 255 } a = true from fun e => by
      have : newKnock cart S a = true := e
      rw [hn] at this; cases this))

/-- A stretch of code that changes nothing that matters. -/
theorem pass_go {kp : List Nat} {stop : Nat → Bool} {n : Nat} {σ τ : SState} (h : closes rom mark stop n kp [σ] [τ] = true)
    (hm : Nat.beq σ.pc mark = false) {s : MS} (hs : SRel rom (env K s.ram) σ s) (hb : s.Bytes)
    (next : ∀ t, SRel rom (env K t.ram) τ t → t.Bytes → Agree kp s.ram t.ram → Go K P t) : Go K P s := by
  have : Then K P s := closes_after (chips_holds K) h (List.mem_singleton.mpr rfl) hs hb fun u hu t ht hbt ha => by
    cases List.mem_singleton.mp hu
    exact next t ht hbt ha
  exact this.go hs hm

/-- What `rest` needs of the state. -/
structure Ready (S : Barn.State) (w : Nat) : Prop where
  fit : Fit S
  fin : S.fin = false
  left : w = bcd S.left

theorem rest_step (hK : Shows i K) {up down : Bool} (hv : Stick v up down) {s : MS} (hs : SRel rom (env K s.ram) (at' 0xF756) s) (hb : s.Bytes)
    (A : Abs s.ram S) (hv4 : Side v w s.ram) (R : Ready S w)
    (next : ∀ t, SRel rom (env K t.ram) (at' 0xF01B) t → t.Bytes → Abs t.ram (rest S i up down) → Go K P t) : Then K P s := by
  have hx := geese_x R.fit
  have G : (moveGeese cart S).y = S.y ∧ (moveGeese cart S).kst = S.kst ∧ (moveGeese cart S).fin = S.fin ∧ (moveGeese cart S).left = S.left := ⟨rfl, rfl, rfl, rfl⟩
  have e0 := flies_eq S
  have E : (between (moveGeese cart S) i.button).y = (moveGeese cart S).y ∧ (between (moveGeese cart S) i.button).kst = (moveGeese cart S).kst ∧
      (between (moveGeese cart S) i.button).fin = (moveGeese cart S).fin ∧ (between (moveGeese cart S) i.button).left = (moveGeese cart S).left ∧
      (between (moveGeese cart S) i.button).g1 = (moveGeese cart S).g1 ∧ (between (moveGeese cart S) i.button).g2 = (moveGeese cart S).g2 ∧
      (between (moveGeese cart S) i.button).g3 = (moveGeese cart S).g3 := by
    unfold between; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold rest at next
  refine geese_step hs hb A hv4 fun t1 r1 b1 A1 v1 => ?_
  -- propeller, windmill and the two counters
  have mid : Go K P t1 := by
    have tail : ∀ t, SRel rom (env K t.ram) (at' 0xF827) t → t.Bytes →
        Abs t.ram (if (fliesOn S).over = true then fliesOn S else turn (spin (fliesOn S) i.button)) → Side v w t.ram → Go K P t := by
      intro t2 r2 b2 A2 v2
      refine (timer_step r2 b2 A2 v2 fun t3 r3 b3 A3 v3 => ?_).go r2 rfl
      refine (pose_step r3 b3 A3 v3 fun t4 r4 b4 A4 v4 => ?_).go r3 rfl
      rw [pose_between _ _ A1.paR A1.waR, ← e0] at A4
      generalize between (moveGeese cart S) i.button = T at E A4 next
      obtain ⟨E1, E2, E3, E4, E5, E6, E7⟩ := E
      -- sounds and the kind of the object
      refine pass_go hum_pass rfl r4 b4 fun t5 r5 b5 a5 => ?_
      have v5 := v4.of (a5 4 (List.mem_cons_self ..)) (a5 0x53 (by decide))
      refine (kind_step r5 b5 (A4.congr fun i hi => a5 i (List.mem_cons_of_mem _ hi)) v5 fun t6 r6 b6 A6 v6 k6 => ?_).go r5 rfl
      refine pass_go blade_pass rfl r6 b6 fun t7 r7 b7 a7 => ?_
      have v7 := v6.of (a7 4 (List.mem_cons_self ..)) (a7 0x53 (by decide))
      have k7 := (a7 0x75 (by decide)).trans k6
      have A7 := A6.congr fun i hi => a7 i (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi))
      -- from the geese hits on
      have last : ∀ B : Barn.State, B = buildings cart T i.leftA → B.g1 = T.g1 → B.g2 = T.g2 → B.g3 = T.g3 →
          ∀ t, SRel rom (env K t.ram) (at' 0xF999) t → t.Bytes → Abs t.ram B → t.ram 4 = v → Go K P t := by
        intro B hB g1 g2 g3 t8 r8 b8 A8 v8
        subst hB
        refine (carry_step r8 b8 A8 v8 ⟨by rw [g1, E5]; exact hx.1, by rw [g2, E6]; exact hx.2.1, by rw [g3, E7]; exact hx.2.2⟩ fun t9 r9 b9 A9 v9 => ?_).go r8 rfl
        refine (move_step hv r9 b9 A9 v9 fun ta ra ba Aa => ?_).go r9 rfl
        refine (scroll_step ra ba Aa fun tb rb bb Ab => ?_).go ra rfl
        exact (launch_step hK rb bb Ab next).go rb rfl
      refine (bump_step hK r7 b7 A7 v7 (E3.trans (G.2.2.1.trans R.fin)) (R.left.trans (by rw [E4, G.2.2.2])) k7
        (fun h t8 r8 b8 A8 v8 k8 => ?_) (fun h hn => ?_)).go r7 rfl
      · have hy : 20 ≤ (struck T).y ∧ (struck T).y ≤ 125 := by
          have : (struck T).y = S.y := by unfold struck; split <;> exact E1.trans G.1
          rw [this]; exact R.fit.y
        have hk : (struck T).kst < 128 → (struck T).kst ≤ 2 := by
          unfold struck; split
          · intro h; have := R.fit.kst; rw [← G.2.1, ← E2] at this; exact this h
          · intro h; exact absurd (show 255 < 128 from h) (by decide)
        have hi : (struck T).idx = T.idx ∧ (struck T).g1 = T.g1 ∧ (struck T).g2 = T.g2 ∧ (struck T).g3 = T.g3 := by
          unfold struck; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
        exact (knocked_step r8 b8 A8 v8 (by rw [hi.1]; exact k8) hy hk
          (last _ (buildings_new T _ h).symm hi.2.1 hi.2.2.1 hi.2.2.2)).go r8 rfl
      · refine last _ (buildings_old T _ h hn).symm ?_ ?_ ?_ <;>
          (unfold passed touchBarn; split <;> (try split) <;> (try split) <;> rfl)
    refine (spin_step hK r1 b1 A1 v1 (fun ho t2 r2 b2 A2 v2 => ?_) (fun ho t2 r2 b2 A2 v2 => ?_)).go r1 rfl
    · exact tail t2 r2 b2 (by rw [ite_eq_left ho]; exact A2) v2
    · refine (turn_step r2 b2 A2 v2 fun t3 r3 b3 A3 v3 => ?_).go r2 rfl
      exact tail t3 r3 b3 (by rw [ho, ite_eq_right Bool.false_ne_true]; exact A3) v3
  exact mid

end Barn.Code
