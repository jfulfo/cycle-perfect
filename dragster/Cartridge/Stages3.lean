import Cartridge.Stages2

/-! # Finish line, position, clock, countdown, switches, Reset -/

namespace Dragster.Cartridge
open Dragster Sym Mos Atari

set_option maxRecDepth 4000

theorem Running.same {p : Nat} {q : Post} {ρ : Nat → Nat} {t : State} {S : Start} {inputs : Nat → Input}
    {k n : Nat} (R : Running p ρ S inputs k n) (h : q.Holds keep ρ t)
    (sub : ∀ i, i ∈ [1, 13, 51 + p, 53 + p, 55 + p, 78 + p, 82 + p, 84 + p, 86 + p] → i ∈ q.same keep)
    (hcc : 76 + p ∈ q.same keep) : Running p t.ram S inputs k n := R.next h sub (h.same _ hcc)

/-- The step that crosses the line, in the rules. -/
theorem legal_of_cross {p : Nat} {ram : Nat → Nat} {S : Start} {inputs : Nat → Input} {k n : Nat}
    (R : Running p ram S inputs k n) (hv : (Dragster.run S inputs k).car.speed ≠ 0)
    (hd : finishPosition < ((Dragster.run S inputs k).dist + (Dragster.run S inputs k).car.speed) / 256) :
    LegalFinish S inputs (k + 1) ∧ (Dragster.run S inputs (k + 1)).clock = n := by
  rw [legalFinish_iff, Dragster.run]
  have hr := R.racing
  have he := R.early
  have hn := R.ticks
  have ht := R.inTime
  rw [R.count]
  generalize Dragster.run S inputs k = r at *
  unfold Race.step
  rw [ite_eq_right (by simp [hr])]
  simp only
  rw [← hn, ite_eq_right ht, ite_eq_left ⟨hv, hd⟩]
  exact ⟨⟨rfl, he⟩, rfl⟩

/-- `ram` at `$F392`: the position has been updated, the finish test comes next. -/
structure Placed (p : Nat) (ram : Nat → Nat) (r : Race) : Prop where
  rpm : ram (40 + p) = r.car.rpm
  speed : ram (64 + p) = r.car.speed
  moving : r.car.speed ≠ 0
  dist : ram (58 + p) * 256 + ram (66 + p) = r.dist + r.car.speed

theorem done_world {p : Nat} (hp : p < 2) {ram : Nat → Nat} (C : Common p ram) (h40 : ram (40 + p) < 32)
    (h82 : ram (82 + p) ≠ 0) (hf : Final ram p) : World ram := C.world hp (Lane.done h40 h82 hf)

theorem line_stage {p : Nat} (hp : p < 2) {s : State} (hs : SRel s.ram (at' 0xF392 p) s)
    (hb : s.Bytes) (C : Common p s.ram) (E : Engine p s.ram)
    (st : s.ram (84 + p) ≠ 0 ∨ ∃ S inputs k n, Running p s.ram S inputs k n ∧
      Placed p s.ram (Dragster.run S inputs k)) (h57 : s.ram 57 < 128) : Go s := by
  refine seg_sound safe_special (line_ok p hp) hs hb (not_finish hs 0xF392 rfl (by decide)) ?_
  have h66 : s.ram (66 + p) < 256 := hb.ram _
  intro q hq t h hbt
  have hn := h.needs'
  simp only [linePosts, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · -- `$F39E`, the finish branch
    have hz := h.z _ rfl
    sem at hn; sem at hz
    have e1 := h.same 1 (by mem hp)
    have e40 := h.same (40 + p) (by mem hp)
    have e57 := h.same 57 (by mem hp)
    have e58 := h.same (58 + p) (by mem hp)
    have e64 := h.same (64 + p) (by mem hp)
    have e66 := h.same (66 + p) (by mem hp)
    have e76 := h.same (76 + p) (by mem hp)
    have e84 := h.same (84 + p) (by mem hp)
    have h58 : s.ram (58 + p) < 256 := hb.ram _
    have C' : Common p t.ram := C.next h (by mem hp) (by rw [e57]; exact id)
    have E' : Engine p t.ram := ⟨by rw [e40]; exact E.rpm, by rw [e76]; exact E.cc,
      by rw [h.same (82 + p) (by mem hp)]; exact E.notDone⟩
    have hx : t.cpu.x = p := (h.at_.regs.x _ rfl).symm
    have r := h.at_.regs
    cases hzf : t.cpu.z with
    | false =>
      -- the branch is taken
      have hpos : 96 < s.ram (58 + p) := by
        rw [hzf] at hz
        have := isZero_0.mp hz
        unfold Mos.cmpDiff at this; omega
      have hfinal : t.ram (84 + p) = 0 → t.ram 13 = 0 ∧ ClockValid t.ram p ∧ 55778 ≤ time t.ram p := by
        intro hpic
        rcases st with hpic' | ⟨S, inputs, k, n, R, W⟩
        · rw [e84] at hpic; exact absurd hpic hpic'
        · have R' : Running p t.ram S inputs k n := R.same h (by mem hp) (by mem hp)
          have hd := W.dist
          obtain ⟨hl, hc⟩ := legal_of_cross R W.moving (by unfold finishPosition; omega)
          have hge := legal_finish_needs_167 S inputs (k + 1) hl
          rw [hc] at hge
          rcases R'.clock with ⟨_, h0⟩ | ⟨h13, hvalid, htime⟩
          · omega
          · exact ⟨h13, hvalid, by rw [htime]; unfold tick; omega⟩
      have hsafe : Safe t := ⟨fun _ _ hpic => by rw [hx] at hpic ⊢; exact (hfinal hpic).2,
        fun hh => absurd (h.at_.pc.symm.trans hh) (by decide : (0xF39E : Nat) ≠ 0xF226)⟩
      have hs2 : SRel t.ram { at' 0xF39E p with z := some (lt 0) } t :=
        ⟨⟨r.a, r.x, r.y, r.sp, r.c, by rw [hzf]; exact Rel.lit _, r.d, r.n⟩, h.at_.pc, h.at_.ram, h.at_.facts⟩
      refine seg_sound safe_special (crossed_ok p hp) hs2 hbt hsafe ?_
      intro q hq u hu hbu
      simp only [crossedPosts, List.mem_singleton] at hq
      subst hq
      have hset := hu.sets'
      sem at hset
      exact go_4A4 hp hu.at_ hbu (done_world hp (C'.next hu (by mem hp) (by rw [hu.same 57 (by mem hp)]; exact id))
        (by omega) (by omega) (by
          have g13 := hu.same 13 (by mem hp)
          have g51 := hu.same (51 + p) (by mem hp)
          have g53 := hu.same (53 + p) (by mem hp)
          have g55 := hu.same (55 + p) (by mem hp)
          have g84 := hu.same (84 + p) (by mem hp)
          unfold Final ClockValid time at *
          rw [g13, g51, g53, g55, g84]
          exact fun _ h0 => ⟨(hfinal h0).1, .inr (hfinal h0).2⟩))
    | true =>
      have hpos : s.ram (58 + p) = 96 := by
        rw [hzf] at hz
        have := isZero_1.mp hz
        unfold Mos.cmpDiff at this; omega
      have hs2 : SRel t.ram { at' 0xF39E p with z := some (lt 1) } t :=
        ⟨⟨r.a, r.x, r.y, r.sp, r.c, by rw [hzf]; exact Rel.lit _, r.d, r.n⟩, h.at_.pc, h.at_.ram, h.at_.facts⟩
      refine seg_sound safe_special (onLine_ok p hp) hs2 hbt ⟨fun _ hh => absurd (hzf.symm.trans hh) (by decide),
        fun hh => absurd (h.at_.pc.symm.trans hh) (by decide : (0xF39E : Nat) ≠ 0xF226)⟩ ?_
      intro q hq u hu hbu
      simp only [List.mem_singleton] at hq
      subst hq
      have f40 := hu.same (40 + p) (by mem hp)
      have f57 := hu.same 57 (by mem hp)
      have f58 := hu.same (58 + p) (by mem hp)
      have f64 := hu.same (64 + p) (by mem hp)
      have f66 := hu.same (66 + p) (by mem hp)
      have f76 := hu.same (76 + p) (by mem hp)
      have f84 := hu.same (84 + p) (by mem hp)
      refine throttle_stage hp hu.at_ hbu (C'.next hu (by mem hp) (by rw [f57]; exact id))
        ⟨by rw [f40]; exact E'.rpm, by rw [f76]; exact E'.cc, by rw [hu.same (82 + p) (by mem hp)]; exact E'.notDone⟩ ?_ (by omega)
      rcases st with hpic | ⟨S, inputs, k, n, R, W⟩
      · left; rw [f84, e84]; exact hpic
      · right
        have hd := W.dist
        exact ⟨S, inputs, k, n, (R.same h (by mem hp) (by mem hp)).same hu (by mem hp) (by mem hp),
          by rw [f40, e40]; exact W.rpm, by rw [f64, e64]; exact W.speed,
          by rw [f58, e58, f66, e66]; exact hd, by omega, by unfold finishPosition; omega⟩
  · sem at hn
    have e40 := h.same (40 + p) (by mem hp)
    have e57 := h.same 57 (by mem hp)
    have e58 := h.same (58 + p) (by mem hp)
    refine throttle_stage hp h.at_ hbt (C.next h (by mem hp) (by rw [e57]; exact id))
      ⟨by rw [e40]; exact E.rpm, by rw [h.same (76 + p) (by mem hp)]; exact E.cc,
        by rw [h.same (82 + p) (by mem hp)]; exact E.notDone⟩ ?_ (by omega)
    rcases st with hpic | ⟨S, inputs, k, n, R, W⟩
    · left; rw [h.same (84 + p) (by mem hp)]; exact hpic
    · right
      have hd := W.dist
      exact ⟨S, inputs, k, n, R.same h (by mem hp) (by mem hp),
        by rw [e40]; exact W.rpm, by rw [h.same (64 + p) (by mem hp)]; exact W.speed,
        by rw [e58, h.same (66 + p) (by mem hp)]; exact hd, by omega, by unfold finishPosition; omega⟩

/-- `ram` at `$F367`: only the clock has been updated. -/
structure Ticked (p : Nat) (ram : Nat → Nat) (r : Race) : Prop where
  rpm : ram (40 + p) = r.car.rpm
  speed : ram (64 + p) = r.car.speed
  dist : ram (58 + p) * 256 + ram (66 + p) = r.dist
  pos : ram (58 + p) ≤ 96

theorem move_stage {p : Nat} (hp : p < 2) {s : State} (hs : SRel s.ram (at' 0xF367 p) s)
    (hb : s.Bytes) (C : Common p s.ram) (E : Engine p s.ram)
    (st : s.ram (84 + p) ≠ 0 ∨ ∃ S inputs k n, Running p s.ram S inputs k n ∧
      Ticked p s.ram (Dragster.run S inputs k)) (h57 : s.ram 57 < 128) : Go s := by
  refine seg_sound safe_special (move_ok p hp) hs hb (not_finish hs 0xF367 rfl (by decide)) ?_
  have h66 : s.ram (66 + p) < 256 := hb.ram _
  have h64 : s.ram (64 + p) < 256 := hb.ram _
  intro q hq t h hbt
  have hn := h.needs'
  have hset := h.sets'
  simp only [movePosts, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> sem at hn <;> sem at hset
  · -- standing still
    have e40 := h.same (40 + p) (by mem hp)
    have e57 := h.same 57 (by mem hp)
    have e58 := h.same (58 + p) (by mem hp)
    refine throttle_stage hp h.at_ hbt (C.next h (by mem hp) (by rw [e57]; exact id))
      ⟨by rw [e40]; exact E.rpm, by rw [h.same (76 + p) (by mem hp)]; exact E.cc,
        by rw [h.same (82 + p) (by mem hp)]; exact E.notDone⟩ ?_ (by omega)
    rcases st with hpic | ⟨S, inputs, k, n, R, W⟩
    · left; rw [h.same (84 + p) (by mem hp)]; exact hpic
    · right
      have hd := W.dist
      have hv := W.speed
      have hps := W.pos
      exact ⟨S, inputs, k, n, R.same h (by mem hp) (by mem hp),
        by rw [e40]; exact W.rpm, by rw [h.same (64 + p) (by mem hp)]; exact hv,
        by rw [e58, h.same (66 + p) (by mem hp)]; omega, by omega, by omega⟩
  · have e40 := h.same (40 + p) (by mem hp)
    have e57 := h.same 57 (by mem hp)
    unfold Mos.addVal Mos.inc at hset
    refine line_stage hp h.at_ hbt (C.next h (by mem hp) (by rw [e57]; exact id))
      ⟨by rw [e40]; exact E.rpm, by rw [h.same (76 + p) (by mem hp)]; exact E.cc,
        by rw [h.same (82 + p) (by mem hp)]; exact E.notDone⟩ ?_ (by omega)
    rcases st with hpic | ⟨S, inputs, k, n, R, W⟩
    · left; rw [h.same (84 + p) (by mem hp)]; exact hpic
    · right
      have hd := W.dist
      have hv := W.speed
      have hps := W.pos
      exact ⟨S, inputs, k, n, R.same h (by mem hp) (by mem hp),
        by rw [e40]; exact W.rpm, by rw [h.same (64 + p) (by mem hp)]; exact hv, by omega, by omega⟩
  · have e40 := h.same (40 + p) (by mem hp)
    have e57 := h.same 57 (by mem hp)
    have e58 := h.same (58 + p) (by mem hp)
    unfold Mos.addVal at hset
    refine line_stage hp h.at_ hbt (C.next h (by mem hp) (by rw [e57]; exact id))
      ⟨by rw [e40]; exact E.rpm, by rw [h.same (76 + p) (by mem hp)]; exact E.cc,
        by rw [h.same (82 + p) (by mem hp)]; exact E.notDone⟩ ?_ (by omega)
    rcases st with hpic | ⟨S, inputs, k, n, R, W⟩
    · left; rw [h.same (84 + p) (by mem hp)]; exact hpic
    · right
      have hd := W.dist
      have hv := W.speed
      exact ⟨S, inputs, k, n, R.same h (by mem hp) (by mem hp),
        by rw [e40]; exact W.rpm, by rw [h.same (64 + p) (by mem hp)]; exact hv, by omega, by omega⟩

/-! ### The clock -/

/-- Adding 3.34 hundredths, two decimal digits at a time. -/
theorem tick_time {A B C A' B' C' j k n : Nat} (h1 : C' + 100 * j = C + 34 + 0) (h2 : B' + 100 * k = B + 3 + j)
    (h3 : A' + 100 * false.toNat = A + 0 + k) (h : A * 10000 + B * 100 + C = n * tick) :
    A' * 10000 + B' * 100 + C' = (n + 1) * tick := by
  have e : false.toNat = 0 := rfl
  rw [e] at h3
  rw [Nat.succ_mul, ← h]
  unfold tick
  clear h e
  omega

theorem clock_stage {p : Nat} (hp : p < 2) {s : State} (hs : SRel s.ram (at0 0xF32E p) s)
    (hb : s.Bytes) (T : Turn s.ram p 0) : Go s := by
  obtain ⟨T1, T2, T3⟩ := T
  have h1 : s.ram 1 < 256 := hb.ram _
  rw [Nat.add_zero] at T1 T2
  rw [Nat.sub_zero, Nat.mod_eq_of_lt h1] at T2
  have C : Common p s.ram := ⟨T1, T3⟩
  refine seg_sound safe_special (clock_ok p hp) hs hb (not_finish hs 0xF32E rfl (by decide)) ?_
  intro q hq t h hbt
  have hn := h.needs'
  have hset := h.sets'
  simp only [clockPosts, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · -- the program is idle
    sem at hn
    have e1 := h.same 1 (by mem hp)
    have e57 := h.same 57 (by mem hp)
    have h57 : s.ram 57 < 256 := hb.ram _
    refine go_4A4 hp h.at_ hbt ((C.next h (by mem hp) (by rw [e57]; exact id)).world hp ?_)
    refine ⟨by rw [h.same (40 + p) (by mem hp)]; exact T2.rpm, ?_, .inl (.inr (.inr (by omega))), by
      have hk := T2.final
      unfold Final ClockValid time at hk ⊢
      rw [h.same 13 (by mem hp), h.same (51 + p) (by mem hp), h.same (53 + p) (by mem hp),
        h.same (55 + p) (by mem hp), h.same (82 + p) (by mem hp), h.same (84 + p) (by mem hp)]
      exact hk⟩
    rw [h.same (82 + p) (by mem hp), h.same (76 + p) (by mem hp)]; exact T2.cc
  · sem at hn; sem at hset
    refine go_4A4 hp h.at_ hbt (done_world hp
      (C.next h (by mem hp) (by rw [h.same 57 (by mem hp)]; exact id)) (by omega) (by omega) ?_)
    have hk := T2.final
    unfold Final ClockValid time at hk ⊢
    rw [h.same 13 (by mem hp), h.same (51 + p) (by mem hp), h.same (53 + p) (by mem hp),
      h.same (55 + p) (by mem hp), h.same (84 + p) (by mem hp)]
    exact fun _ => hk hn
  · -- still counting down
    sem at hn
    have h57 : s.ram 57 < 256 := hb.ram _
    have e13 := h.same 13 (by mem hp)
    have e40 := h.same (40 + p) (by mem hp)
    have e57 := h.same 57 (by mem hp)
    refine move_stage hp h.at_ hbt (C.next h (by mem hp) (by rw [e57]; exact id))
      ⟨by rw [e40]; exact T2.rpm, by rw [h.same (76 + p) (by mem hp)]; exact T2.cc hn.2.1,
        by rw [h.same (82 + p) (by mem hp)]; exact hn.2.1⟩ ?_ (by omega)
    rcases T2.state with ho | ⟨S, inputs, k, hf, hc, H⟩
    · left
      rw [h.same (84 + p) (by mem hp)]
      rcases ho with ho | ho | ho
      · exact absurd hn.2.1 ho
      · exact ho
      · omega
    · right
      have h0 : (Dragster.run S inputs k).clock = 0 := by
        rcases H.clock with hk | hk
        · exact hk.2
        · exact absurd hk.1 hn.1
      refine ⟨S, inputs, k, 0, ⟨H.racing, H.early, H.gear, ?_, ?_, .inl ⟨by rw [e13]; exact hn.1, rfl⟩, ?_, by decide,
        ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · rw [h.same 1 (by mem hp)]; exact hf
      · rw [e13]; exact hc
      · rw [e13, ite_eq_right hn.1, h0]
      · rw [h.same (76 + p) (by mem hp)]; exact H.cc
      · rw [h.same (86 + p) (by mem hp)]; exact H.held
      · rw [h.same (78 + p) (by mem hp)]; exact H.notBlown
      · rw [h.same (82 + p) (by mem hp)]; exact H.notDone
      · rw [h.same (84 + p) (by mem hp)]; exact H.noPicture
      · rw [e40]; exact H.rpm
      · rw [h.same (64 + p) (by mem hp)]; exact H.speed
      · rw [h.same (58 + p) (by mem hp), h.same (66 + p) (by mem hp)]; exact H.dist
      · rw [h.same (58 + p) (by mem hp)]; exact H.pos
  · -- the clock ticks
    simp only [carry1, carry2, carry3] at hn hset
    simp only [Needs, Sets, yes, no, zE, negE, cl, lt, E.ev, U.ev, T.ev, isZero_1, bit7_0, and_true] at hn hset
    obtain ⟨hcarry, h13, h82, h57'⟩ := hn
    obtain ⟨b55, b53, b51⟩ := hset
    have h57 : s.ram 57 < 256 := hb.ram _
    have e13 := h.same 13 (by mem hp)
    have e40 := h.same (40 + p) (by mem hp)
    have e57 := h.same 57 (by mem hp)
    refine move_stage hp h.at_ hbt (C.next h (by mem hp) (by rw [e57]; exact id))
      ⟨by rw [e40]; exact T2.rpm, by rw [h.same (76 + p) (by mem hp)]; exact T2.cc h82, by rw [h.same (82 + p) (by mem hp)]; exact h82⟩ ?_ (by omega)
    rcases T2.state with ho | ⟨S, inputs, k, hf, hc, H⟩
    · left
      rw [h.same (84 + p) (by mem hp)]
      rcases ho with ho | ho | ho
      · exact absurd h82 ho
      · exact ho
      · omega
    · right
      obtain ⟨hvalid, htime⟩ : ClockValid s.ram p ∧ time s.ram p = (Dragster.run S inputs k).clock * tick := by
        rcases H.clock with hk | hk
        · exact absurd h13 hk.1
        · exact hk.2
      obtain ⟨v51, v53, v55⟩ := hvalid
      have d1 := dadd_digits _ (hb.ram (55 + p)) v55 0x34 (by decide) 0 (by decide)
      have d2 := dadd_digits _ (hb.ram (53 + p)) v53 0x03 (by decide) _ (toNat_lt (daddCarry (s.ram (55 + p)) 0x34 0))
      have d3 := dadd_digits _ (hb.ram (51 + p)) v51 0x00 (by decide) _
        (toNat_lt (daddCarry (s.ram (53 + p)) 0x03 (daddCarry (s.ram (55 + p)) 0x34 0).toNat))
      rw [hcarry] at d3
      rw [← b55] at d1
      rw [← b53] at d2
      rw [← b51] at d3
      have c34 : digits 0x34 = 34 := rfl
      have c03 : digits 0x03 = 3 := rfl
      have c00 : digits 0x00 = 0 := rfl
      have htime' : time t.ram p = ((Dragster.run S inputs k).clock + 1) * tick := by
        rw [c34] at d1; rw [c03] at d2; rw [c00] at d3
        exact tick_time d1.2 d2.2 d3.2 htime
      have hsmall : time t.ram p < 1000000 := by
        have b1 : digits (t.ram (51 + p)) < 100 := by have := d3.1; unfold isBcd at this; unfold digits; omega
        have b2 : digits (t.ram (53 + p)) < 100 := by have := d2.1; unfold isBcd at this; unfold digits; omega
        have b3 : digits (t.ram (55 + p)) < 100 := by have := d1.1; unfold isBcd at this; unfold digits; omega
        unfold time; omega
      refine ⟨S, inputs, k, (Dragster.run S inputs k).clock + 1, ⟨H.racing, H.early, H.gear, ?_, ?_,
        .inr ⟨by rw [e13]; exact h13, ⟨d3.1, d2.1, d1.1⟩, htime'⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · rw [h.same 1 (by mem hp)]; exact hf
      · rw [e13]; exact hc
      · rw [e13, ite_eq_left h13]
      · rw [← htime']; unfold clockLimit; omega
      · rw [h.same (76 + p) (by mem hp)]; exact H.cc
      · rw [h.same (86 + p) (by mem hp)]; exact H.held
      · rw [h.same (78 + p) (by mem hp)]; exact H.notBlown
      · rw [h.same (82 + p) (by mem hp)]; exact H.notDone
      · rw [h.same (84 + p) (by mem hp)]; exact H.noPicture
      · rw [e40]; exact H.rpm
      · rw [h.same (64 + p) (by mem hp)]; exact H.speed
      · rw [h.same (58 + p) (by mem hp), h.same (66 + p) (by mem hp)]; exact H.dist
      · rw [h.same (58 + p) (by mem hp)]; exact H.pos
  · -- 99.99: the race is over
    simp only [carry1, carry2, carry3] at hn
    simp only [Needs, yes, no, zE, negE, cl, lt, E.ev, U.ev, T.ev, isZero_1, bit7_0, and_true] at hn
    obtain ⟨_, h13, h82, h57'⟩ := hn
    simp only [Sets, cl, lt, E.ev, T.ev, and_true] at hset
    obtain ⟨b82, b40, b51, b53, b55⟩ := hset
    have h57 : s.ram 57 < 256 := hb.ram _
    refine go_4A4 hp h.at_ hbt (done_world hp
      (C.next h (by mem hp) (by rw [h.same 57 (by mem hp)]; exact id)) (by omega) (by omega) ?_)
    intro _ hpic
    rw [h.same (84 + p) (by mem hp)] at hpic
    rw [h.same 13 (by mem hp)]
    refine ⟨h13, .inr ?_⟩
    have hvalid : ClockValid s.ram p := by
      rcases T2.state with ho | ⟨S, inputs, k, hf, hc, H⟩
      · rcases ho with ho | ho | ho
        · exact absurd h82 ho
        · exact absurd hpic ho
        · omega
      · rcases H.clock with hk | hk
        · exact absurd h13 hk.1
        · exact hk.2.1
    have d1 := dadd_digits _ (hb.ram (55 + p)) hvalid.2.2 0x34 (by decide) 0 (by decide)
    unfold ClockValid time
    rw [b51, b53, b55]
    have c99 : digits 0x99 = 99 := rfl
    rw [c99]
    exact ⟨⟨by decide, by decide, d1.1⟩, by omega⟩

/-! ### Countdown, Select and Reset -/

/-- Like `Turn ram p 0`, but the countdown has not been decremented yet. -/
def Before (ram : Nat → Nat) (p : Nat) : Prop :=
  ram 1 % 2 = 1 - p ∧ Lane ram p (ram 1 % 256) (ram 13 - 1) ∧ Lane ram (1 - p) ((ram 1 + 1) % 256) (ram 13 - 2)

theorem Before.congr {p : Nat} (hp : p < 2) {q : Post} {ρ : Nat → Nat} {t : State} (B : Before ρ p)
    (h : q.Holds keep ρ t) (sub : ∀ i, i ∈ 1 :: 13 :: 57 :: (laneCells 0 ++ laneCells 1) → i ∈ q.same keep) :
    Before t.ram p := by
  have g := fun i hi => h.same i (sub i hi)
  have e1 := g 1 (by simp)
  have e13 := g 13 (by simp)
  have e57 := g 57 (by simp)
  obtain ⟨B1, B2, B3⟩ := B
  unfold Before
  rw [e1, e13]
  refine ⟨B1, B2.congr (fun i hi => g i ?_) e13 (by rw [e57]; exact id),
    B3.congr (fun i hi => g i ?_) e13 (by rw [e57]; exact id)⟩
  · rcases two hp with rfl | rfl <;> simp [hi]
  · rcases two hp with rfl | rfl <;> simp at hi ⊢ <;> simp [hi]

/-- After Select (and after power-on) nobody is racing. -/
theorem idle_turn {p : Nat} (hp : p < 2) {ram : Nat → Nat} (h1 : ram 1 % 2 = 1 - p) (a : ram 40 < 32)
    (b : ram 41 < 32) (c : ram 82 ≠ 0) (d : ram 83 ≠ 0) (e : ram 13 = 0) (f : ram 51 = 0xAA)
    (g : ram 52 = 0xAA) : Turn ram p 0 := by
  have f0 : Final ram 0 := fun _ _ => ⟨e, .inl f⟩
  have f1 : Final ram 1 := fun _ _ => ⟨e, .inl g⟩
  refine ⟨h1, ?_, ?_⟩ <;> rcases two hp with rfl | rfl <;> apply Lane.done <;> assumption

theorem count_stage {p : Nat} (hp : p < 2) {s : State} (hs : SRel s.ram (at' 0xF2EE p) s)
    (hb : s.Bytes) (B : Before s.ram p) : Go s := by
  refine seg_sound safe_special (count_ok p hp) hs hb (not_finish hs 0xF2EE rfl (by decide)) ?_
  have h13 : s.ram 13 < 256 := hb.ram _
  intro q hq t h hbt
  have hn := h.needs'
  have hset := h.sets'
  obtain ⟨B1, B2, B3⟩ := B
  simp only [countPosts, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · sem at hn
    have e1 := h.same 1 (by mem hp)
    have e13 := h.same 13 (by mem hp)
    have e57 := h.same 57 (by mem hp)
    refine clock_stage hp h.at_ hbt ⟨by rw [e1]; exact B1, ?_, ?_⟩ <;> rw [e1, e13]
    · rw [show s.ram 13 - 0 = s.ram 13 - 1 by omega]
      exact B2.congr (fun i hi => h.same i (by revert i; mem hp)) e13 (by rw [e57]; exact id)
    · rw [show s.ram 13 - (0 + 1) = s.ram 13 - 2 by omega]
      exact B3.congr (fun i hi => h.same i (by revert i; mem hp)) e13 (by rw [e57]; exact id)
  · sem at hn; sem at hset
    unfold Mos.dec at hn hset
    have e1 := h.same 1 (by mem hp)
    have e57 := h.same 57 (by mem hp)
    refine clock_stage hp h.at_ hbt ⟨by rw [e1]; exact B1, ?_, ?_⟩ <;> rw [e1]
    · rw [show t.ram 13 - 0 = s.ram 13 - 1 by omega]
      exact B2.count (fun i hi => h.same i (by revert i; mem hp)) hn.1 e57 (.inl (by omega))
    · rw [show t.ram 13 - (0 + 1) = s.ram 13 - 2 by omega]
      exact B3.count (fun i hi => h.same i (by revert i; mem hp)) hn.1 e57 (.inl (by omega))
  · -- the race starts
    sem at hn; sem at hset
    unfold Mos.dec at hn hset
    unfold Mos.shr at hset
    obtain ⟨z13, z51, z52, z53, z54, z55, z56⟩ := hset
    have h1 : s.ram 13 = 1 := by omega
    have y51 : t.ram 51 = 0 := by omega
    have y52 : t.ram 52 = 0 := by omega
    have y53 : t.ram 53 = 0 := by omega
    have y54 : t.ram 54 = 0 := by omega
    have y55 : t.ram 55 = 0 := by omega
    have y56 : t.ram 56 = 0 := by omega
    have e1 := h.same 1 (by mem hp)
    have e57 := h.same 57 (by mem hp)
    refine clock_stage hp h.at_ hbt ⟨by rw [e1]; exact B1, ?_, ?_⟩ <;> rw [e1]
    · rw [show t.ram 13 - 0 = s.ram 13 - 1 by omega]
      refine B2.count (fun i hi => h.same i (by revert i; mem hp)) hn.1 e57 (.inr ⟨by omega, ?_⟩)
      rcases two hp with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> assumption
    · rw [show t.ram 13 - (0 + 1) = s.ram 13 - 2 by omega]
      refine B3.count (fun i hi => h.same i (by revert i; mem hp)) hn.1 e57 (.inr ⟨by omega, ?_⟩)
      rcases two hp with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> assumption
  · -- Select
    have e1 := h.same 1 (by mem hp)
    have r0 : s.ram 40 < 32 ∧ s.ram 41 < 32 := by
      have h2 := B2.rpm; have h3 := B3.rpm
      rcases two hp with rfl | rfl <;> exact ⟨by omega, by omega⟩
    refine clock_stage hp h.at_ hbt (idle_turn hp (by rw [e1]; exact B1) (by rw [h.same 40 (by mem hp)]; exact r0.1)
      (by rw [h.same 41 (by mem hp)]; exact r0.2) ?_ ?_ (h.sets 13 (lt 0) (by simp [selectSets, all, lt]))
      (h.sets 51 (lt 170) (by simp [selectSets, all, lt])) (h.sets 52 (lt 170) (by simp [selectSets, all, lt])))
    · rw [h.sets 82 (lt 30) (by simp [selectSets, all, lt])]; exact (by decide : (30 : Nat) ≠ 0)
    · rw [h.sets 83 (lt 30) (by simp [selectSets, all, lt])]; exact (by decide : (30 : Nat) ≠ 0)

theorem reset_stage {p : Nat} (hp : p < 2) {s : State} (hs : SRel s.ram (at' 0xF2E9 p) s)
    (hb : s.Bytes) (B : Before s.ram p) : Go s := by
  refine seg_sound safe_special (reset_ok p hp) hs hb (not_finish hs 0xF2E9 rfl (by decide)) ?_
  intro q hq t h hbt
  have r0 : s.ram 40 < 32 ∧ s.ram 41 < 32 := by
    have h2 := B.2.1.rpm; have h3 := B.2.2.rpm
    rcases two hp with rfl | rfl <;> exact ⟨by omega, by omega⟩
  simp only [resetPosts, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · have e1 := h.same 1 (by mem hp)
    have e40 := h.same 40 (by mem hp)
    have e41 := h.same 41 (by mem hp)
    have hset := h.sets'
    simp only [resetSets] at hset
    sem at hset
    have B1 := B.1
    have fr : ∀ r, r < 2 → ∀ f c, f < 256 → Lane t.ram r f c := by
      intro r hr f c hf
      rcases two hr with rfl | rfl
      · refine Lane.fresh hf (show t.ram 40 < 32 by omega) (by omega) ?_ (show t.ram 86 = 4 by omega)
        simp only [List.forall_mem_cons]
        exact ⟨show t.ram 58 = 0 by omega, show t.ram 64 = 0 by omega, show t.ram 66 = 0 by omega,
          show t.ram 76 = 0 by omega, show t.ram 78 = 0 by omega, show t.ram 82 = 0 by omega,
          show t.ram 84 = 0 by omega, fun _ h => by cases h⟩
      · refine Lane.fresh hf (show t.ram 41 < 32 by omega) (by omega) ?_ (show t.ram 87 = 4 by omega)
        simp only [List.forall_mem_cons]
        exact ⟨show t.ram 59 = 0 by omega, show t.ram 65 = 0 by omega, show t.ram 67 = 0 by omega,
          show t.ram 77 = 0 by omega, show t.ram 79 = 0 by omega, show t.ram 83 = 0 by omega,
          show t.ram 85 = 0 by omega, fun _ h => by cases h⟩
    exact .here ⟨hbt, ⟨1 - p, by omega, by rw [e1]; omega, fr _ (by omega) _ _ (Nat.mod_lt _ (by decide)),
      fr _ (by omega) _ _ (Nat.mod_lt _ (by decide))⟩, _, points_top p hp, h.at_⟩
  · have e1 := h.same 1 (by mem hp)
    refine clock_stage hp h.at_ hbt (idle_turn hp (by rw [e1]; exact B.1) (by rw [h.same 40 (by mem hp)]; exact r0.1)
      (by rw [h.same 41 (by mem hp)]; exact r0.2) ?_ ?_ (h.sets 13 (lt 0) (by simp [selectSets, all, lt]))
      (h.sets 51 (lt 170) (by simp [selectSets, all, lt])) (h.sets 52 (lt 170) (by simp [selectSets, all, lt])))
    · rw [h.sets 82 (lt 30) (by simp [selectSets, all, lt])]; exact (by decide : (30 : Nat) ≠ 0)
    · rw [h.sets 83 (lt 30) (by simp [selectSets, all, lt])]; exact (by decide : (30 : Nat) ≠ 0)

theorem switch_stage {p : Nat} (hp : p < 2) {s : State} (hs : SRel s.ram (at' 0xF2C8 p) s)
    (hb : s.Bytes) (B : Before s.ram p) : Go s := by
  refine seg_sound safe_special (switch_ok p hp) hs hb (not_finish hs 0xF2C8 rfl (by decide)) ?_
  intro q hq t h hbt
  simp only [switchPosts, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact reset_stage hp h.at_ hbt (B.congr hp h (by mem hp))
  · exact count_stage hp h.at_ hbt (B.congr hp h (by mem hp))

/-- From `$F29A`: the frame counter goes up by one, then everything above happens. -/
theorem frame_steps {p : Nat} (hp : p < 2) {s : State}
    (hs : SRel s.ram { at' 0xF29A p with facts := parity p } s) (hb : s.Bytes) (W : World s.ram) :
    Steps ntsc Safe J s := by
  refine seg_steps safe_special (inc_ok p hp) hs hb (not_finish hs 0xF29A rfl (by decide)) ?_
  have hpar : s.ram 1 % 2 = p := by
    have := hs.facts _ _ (List.mem_singleton.mpr rfl)
    simp only [E.ev, B.ev] at this
    rw [← this]; exact (Nat.and_one_is_mod _).symm
  have h1 : s.ram 1 < 256 := hb.ram _
  have h57 : s.ram 57 < 256 := hb.ram _
  obtain ⟨p', hp', T1, T2, T3⟩ := W
  have hpp : p' = p := by omega
  subst hpp
  intro q hq t h hbt
  have hn := h.needs'
  have hset := h.sets'
  have fin : t.ram 1 = (s.ram 1 + 1) % 256 → (128 ≤ s.ram 57 → 128 ≤ t.ram 57) → t.ram 13 = s.ram 13 →
      (∀ i, i ∈ laneCells p' → t.ram i = s.ram i) → (∀ i, i ∈ laneCells (1 - p') → t.ram i = s.ram i) →
      Before t.ram p' := by
    intro e1 e57 e13 c1 c2
    refine ⟨by omega, ?_, ?_⟩
    · rw [e13, show t.ram 1 % 256 = (s.ram 1 + 1) % 256 by omega]
      exact T2.congr c1 e13 e57
    · rw [e13, show (t.ram 1 + 1) % 256 = (s.ram 1 + (1 + 1)) % 256 by omega]
      exact T3.congr c2 e13 e57
  simp only [incPosts, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> sem at hn <;> sem at hset <;> unfold Mos.inc at hn hset
  · exact switch_stage hp h.at_ hbt (fin hset (by rw [h.same 57 (by mem hp)]; exact id) (h.same 13 (by mem hp))
      (fun i hi => h.same i (by revert i; mem hp)) (fun i hi => h.same i (by revert i; mem hp)))
  · exact switch_stage hp h.at_ hbt (fin hset.1 (by omega) (h.same 13 (by mem hp))
      (fun i hi => h.same i (by revert i; mem hp)) (fun i hi => h.same i (by revert i; mem hp)))
  · unfold Mos.shr at hset
    exact switch_stage hp h.at_ hbt (fin hset.1 (by omega) (h.same 13 (by mem hp))
      (fun i hi => h.same i (by revert i; mem hp)) (fun i hi => h.same i (by revert i; mem hp)))

end Dragster.Cartridge
