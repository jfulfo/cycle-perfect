/-
  From every start-up state the game can be played for ever: the argument that
  joins the finite checks of Start.lean to the replay theorem.
-/
import GBLean.Start
import GBLean.Par
namespace GB
open Replay

/-! ### Joining the movie -/

/-- we join the movie before this joypad byte -/
def joinAt : Nat := 13
/-- the movie's own state at that moment -/
def joined (rom : ByteArray) (mv : Movie) : Core Tr :=
  match gameBoy.frames noFault (fun _ => 0) frameFuel (mv.pre.take joinAt) (Machine.powerOn rom 0) 0 with
  | some (m, _) => m.on ⟨m.bus, ⟨ByteArray.mk (Array.replicate 0x2000 0), ByteArray.mk (Array.replicate 0x2000 0),
      ByteArray.mk (Array.replicate 0x80 0), ByteArray.mk (Array.replicate 0xA0 0)⟩, false, false⟩
  | none => (dummy rom).on { (dummy rom).bus with free := false }

/-! ### Check 4: every value of the divider has a route -/

def coverOk (φs : List Nat) (es : Array Edge) (cover : Array (Nat × Nat)) (tgt : Nat) (d : UInt16) : Bool :=
  (List.range 16384).all fun i =>
    match cover[i]? with
    | none => false
    | some (i1, i2) =>
      match es[i1]?, es[i2]? with
      | some e1, some e2 => φs.contains e1.src && e1.dst == e2.src && e2.dst == tgt &&
          4 * i.toUInt16 + e1.d + e2.d + d == 0
      | _, _ => false

/-- What the finite checks show, all but the replay of the movie itself. -/
structure Routes (rom : ByteArray) (mv : Movie) where
  phases : List Nat
  edges  : Array Edge
  cover  : Array (Nat × Nat)
  target : Nat
  shift  : UInt16
  starts : ∀ mo pos, pos < 17556 → ∃ e : UInt16, ∀ φ ∈ phases, ∃ c, c < 17556 ∧
             Reach (trStart rom mo pos c) (node rom φ) (4 * e)
  resets : ∀ e ∈ edges, Reach (node rom e.src) (node rom e.dst) e.d
  all    : coverOk phases edges cover target shift = true
  join   : sameBut (node rom target) (joined rom mv) shift = true

theorem low_iff (x : UInt16) : x &&& 3 = 0 ↔ x.toNat % 4 = 0 := by
  have h3 : x.toNat &&& 3 = x.toNat % 4 := Nat.and_two_pow_sub_one_eq_mod x.toNat 2
  rw [← UInt16.toNat_inj, UInt16.toNat_and, ← h3]; rfl

theorem quarter (x : UInt16) (h : x &&& 3 = 0) : ∃ i, i < 16384 ∧ 4 * i.toUInt16 = x := by
  have h' := (low_iff x).mp h
  have hl := x.toNat_lt
  refine ⟨x.toNat / 4, by omega, ?_⟩
  apply UInt16.toNat_inj.mp
  rw [UInt16.toNat_mul]
  show 4 * (x.toNat / 4 % 65536) % 65536 = x.toNat
  omega

theorem low_add {x e : UInt16} (h : x &&& 3 = 0) : (x + 4 * e) &&& 3 = 0 := by
  have h' := (low_iff x).mp h
  rw [low_iff, UInt16.toNat_add, UInt16.toNat_mul]
  show (x.toNat + 4 * e.toNat % 65536) % 65536 % 4 = 0
  omega

/-- **Every start leads into the movie.** -/
theorem Routes.route {rom : ByteArray} {mv : Movie} (r : Routes rom mv) (x : Start) (hx : x.div &&& 3 = 0) :
    ∃ c, c < 17556 ∧ ∃ is, gameBoy.frames noFault (fun _ => 0) frameFuel is (x.machine rom c) 0
      = some ((joined rom mv).on (joined rom mv).bus.s, 0) := by
  obtain ⟨e, he⟩ := r.starts x.model x.pos x.hpos
  obtain ⟨i, hi, hd⟩ := quarter _ (low_add (e := e) hx)
  have hc := List.all_eq_true.mp r.all i (List.mem_range.mpr hi)
  split at hc
  · cases hc
  · split at hc
    · rename_i e1 e2 h1 h2
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
      obtain ⟨⟨⟨m1, m2⟩, m3⟩, m4⟩ := hc
      obtain ⟨c, hc, r1⟩ := he _ m1
      have r3 := r.resets _ (Array.mem_of_getElem? h1)
      have r4 := r.resets _ (Array.mem_of_getElem? h2)
      rw [m2] at r3; rw [m3] at r4
      have r5 : Reach (node rom r.target) (joined rom mv) r.shift := reach_run (is := []) rfl r.join
      have hall := ((r1.trans r3).trans r4).trans r5
      obtain ⟨b, hb, rel⟩ := start_rel rom x c
      obtain ⟨is, b', hf, rel'⟩ := hall _ _ rel
      refine ⟨c, hc, is, ?_⟩
      have hz : x.div + (4 * e + e1.d + e2.d + r.shift) = 0 := by
        have := m4; rw [hd] at this
        simpa only [UInt16.add_assoc] using this
      rw [hz] at rel'
      have hfree : (joined rom mv).bus.free = false := by
        unfold joined; split <;> rfl
      rw [hb, hf, rel_zero hfree rel']
    · cases hc

/-! ### Playing on for ever -/

/-- What it means that the console, started in state `s` with the joypad stream
`u`, plays for ever:

* it never does anything the model does not cover;
* from some point on it is in no state but "a piece is in play", in particular
  never in a game over state, and never paused;
* it completes rows again and again, without end;
* and time does not stop: any number of joypad bytes is eventually taken. -/
def NeverEnds (s : Machine) (u : Nat → UInt8) : Prop :=
  let c := gameBoy.run u (s, 0)
  (∀ n, (c n).1.bus.fault = 0) ∧
  (∃ N, ∀ n, N ≤ n → (c n).1.ram stateByte = 0 ∧ (c n).1.ram pauseByte = 0) ∧
  (∀ N, ∃ n, N ≤ n ∧ (c n).1.ram flashByte = 6) ∧
  (∀ F, ∃ n, F ≤ (c n).2)

theorem forever_from {rom : ByteArray} {mv : Movie} (h : checkTetris rom 0 mv = true) (s0 : Machine)
    (hs : s0.bus.fault = 0) (is : List UInt8)
    (hr : gameBoy.frames noFault (fun _ => 0) frameFuel is s0 0 = some ((joined rom mv).on (joined rom mv).bus.s, 0)) :
    ∃ u, NeverEnds s0 u := by
  simp only [checkTetris, Bool.and_eq_true] at h
  have h := h.2
  unfold check at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hne, _⟩, h⟩ := h
  have hne : mv.loop ≠ [] := by
    intro h0; rw [h0] at hne; simp at hne
  split at h
  case h_1 => cases h
  case h_2 S a hpre =>
  split at h
  case h_1 => cases h
  case h_2 S' hits hloop =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hS, hall⟩ := h
  subst hS
  -- the movie's own lead-in, from where we join it
  have hpre' : gameBoy.frames noFault (fun _ => 0) frameFuel (is ++ mv.pre.drop joinAt) s0 0 = some (S', a) := by
    unfold runPre at hpre
    have hpre : gameBoy.frames noFault (fun _ => 0) frameFuel (mv.pre.take joinAt ++ mv.pre.drop joinAt)
        (Machine.powerOn rom 0) 0 = some (S', a) := by rw [List.take_append_drop]; exact hpre
    rw [frames_append] at hpre
    rw [frames_append, hr]
    unfold joined
    cases hc : gameBoy.frames noFault (fun _ => 0) frameFuel (mv.pre.take joinAt) (Machine.powerOn rom 0) 0 with
    | none => rw [hc] at hpre; cases hpre
    | some p =>
      have hz := frames_zero _ _ _ _ _ hc
      rw [hc] at hpre
      obtain ⟨m, q⟩ := p
      dsimp only at hz; subst hz
      exact hpre
  generalize hws : tetrisGoal ++ mv.watches = ws at *
  generalize is ++ mv.pre.drop joinAt = pre at hpre'
  obtain ⟨f1, f2, f3, f4⟩ := gameBoy.forever noFault (okLoop ws) (hitMask ws)
    frameFuel s0 S' pre mv.loop hne a hits hpre' hloop
  have mem : ∀ w ∈ tetrisGoal, w ∈ ws := fun w hw => hws ▸ List.mem_append_left _ hw
  have always : ∀ n, pre.length < (gameBoy.run (script pre mv.loop hne) (s0, 0) n).2 →
      ∀ w ∈ ws, w.reach = false → w.holds (gameBoy.run (script pre mv.loop hne) (s0, 0) n).1 = true := by
    intro n hn w hw hr
    have := f2 n hn
    simp only [okLoop, Bool.and_eq_true, List.all_eq_true] at this
    have := this.2 w hw
    simp only [hr, Bool.false_or] at this
    exact this
  refine ⟨script pre mv.loop hne, ?_, ?_, ?_, f4⟩
  · intro n
    rcases Nat.lt_or_ge pre.length (gameBoy.run (script pre mv.loop hne) (s0, 0) n).2 with hn | hn
    · have := f2 n hn
      simp only [okLoop, noFault, Bool.and_eq_true, beq_iff_eq] at this
      exact this.1
    · cases n with
      | zero => exact hs
      | succ n =>
        have := f1 (n + 1) (Nat.succ_pos _) hn
        simp only [noFault, beq_iff_eq] at this
        exact this
  · obtain ⟨N, hN⟩ := f4 (pre.length + 1)
    refine ⟨N, fun n hn => ?_⟩
    have hc := Nat.lt_of_lt_of_le hN (gameBoy.count_mono (script pre mv.loop hne) (s0, 0) N n hn)
    constructor
    · exact single_has 0 _ (Or.inl rfl) (always n hc ⟨stateByte, false, single 0⟩ (mem _ (by simp [tetrisGoal])) rfl)
    · exact single_has 0 _ (Or.inl rfl) (always n hc ⟨pauseByte, false, single 0⟩ (mem _ (by simp [tetrisGoal])) rfl)
  · intro N
    obtain ⟨i, hi, hw⟩ := List.getElem_of_mem (mem ⟨flashByte, true, single 6⟩ (by simp [tetrisGoal]))
    obtain ⟨n, h1, h2, h3⟩ := f3 i (allHit_testBit _ _ hall i hi (by rw [hw])) N
    obtain ⟨_, h4⟩ := hitMask_testBit _ _ _ h3
    rw [hw] at h4
    exact ⟨n, h1, single_has 6 _ (Or.inr rfl) h4⟩

theorem start_fault (rom : ByteArray) (x : Start) (c : Nat) : (x.machine rom c).bus.fault = 0 := by
  unfold Start.machine; cases x.model <;> rfl

/-- for a divider that is a multiple of 4 -/
theorem Routes.forever {rom : ByteArray} {mv : Movie} (r : Routes rom mv) (h : checkTetris rom 0 mv = true)
    (x : Start) (hx : x.div &&& 3 = 0) : ∃ c, c < 17556 ∧ ∃ u, NeverEnds (x.machine rom c) u := by
  obtain ⟨c, hc, is, hr⟩ := r.route x hx
  exact ⟨c, hc, forever_from h _ (start_fault rom x c) is hr⟩

end GB
