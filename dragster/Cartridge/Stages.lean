import Cartridge.Frame

/-! # The stages of one served frame, last one first -/

namespace Dragster.Cartridge
open Dragster Sym Mos Atari

theorem go_466 {p : Nat} (hp : p < 2) {t : State} (h : SRel t.ram (at' 0xF466 p) t) (hb : t.Bytes)
    (hw : World t.ram) : Go t := .here ⟨hb, hw, _, points_466 p hp, h⟩

theorem go_4A4 {p : Nat} (hp : p < 2) {t : State} (h : SRel t.ram (at' 0xF4A4 p) t) (hb : t.Bytes)
    (hw : World t.ram) : Go t := .here ⟨hb, hw, _, points_4A4 p hp, h⟩

/-- The race after clock, position, engine and speed have been done, before the gear shift. -/
structure Rolled (p : Nat) (ram : Nat → Nat) (r : Race) (fire : Bool) : Prop where
  alive : ¬ 32 ≤ throttle (ram 1) (effective r.car) fire r.car.rpm
  rpm : ram (40 + p) = (pulled (effective r.car) (throttle (ram 1) (effective r.car) fire r.car.rpm) r.car.speed).1
  speed : ram (64 + p) = (pulled (effective r.car) (throttle (ram 1) (effective r.car) fire r.car.rpm) r.car.speed).2
  dist : ram (58 + p) * 256 + ram (66 + p) = r.dist + r.car.speed
  pos : ram (58 + p) ≤ 96
  notOver : ¬ (r.car.speed ≠ 0 ∧ finishPosition < (r.dist + r.car.speed) / 256)

theorem step_eq {p : Nat} {ram : Nat → Nat} {S : Start} {inputs : Nat → Input} {k n : Nat} {i : Input}
    (R : Running p ram S inputs k n) (W : Rolled p ram (Dragster.run S inputs k) i.fire) :
    Dragster.run S (withInput inputs k i) (k + 1) =
      { car := { rpm := ram (40 + p), speed := ram (64 + p)
                 gear := if ((Dragster.run S inputs k).car.held && !i.left) = true
                   then min ((Dragster.run S inputs k).car.gear + 1) 4 else (Dragster.run S inputs k).car.gear
                 clutch := if ((Dragster.run S inputs k).car.held && !i.left) = true then false
                   else if (i.left && !(Dragster.run S inputs k).car.held) = true then true
                   else (Dragster.run S inputs k).car.clutch
                 held := i.left }
        dist := (Dragster.run S inputs k).dist + (Dragster.run S inputs k).car.speed
        clock := n, status := .racing
        early := (Dragster.run S inputs k).car.held && !i.left && decide (ram 13 ≠ 0) } := by
  rw [run_step, W.rpm, W.speed]
  have hr := R.racing
  have he := R.early
  have hn := R.ticks
  have ht := R.inTime
  have ha := W.alive
  have ho := W.notOver
  rw [R.frame, R.count]
  generalize Dragster.run S inputs k = r at *
  unfold Race.step
  rw [ite_eq_right (by simp [hr])]
  simp only
  rw [← hn, ite_eq_right ht, ite_eq_right ho, next_eq ha, he]
  simp

theorem and4 : ∀ x, x < 256 → x &&& 4 = 0 ∨ x &&& 4 = 4 := by decide +kernel

theorem clutch_cell : ∀ c, c ∈ gearCells → Mos.shr (Mos.shl c 0) 1 = c % 128 + 128 ∧
    Mos.shr (Mos.shl c 0) 1 ∈ gearCells := by decide
theorem up_cell : ∀ c, c ∈ gearCells → (Mos.inc c &&& 127) = c % 128 + 1 ∧
    ((Mos.inc c &&& 127) < 4 → (Mos.inc c &&& 127) ∈ gearCells) := by decide

/-- Bits of the cells after the shift. -/
theorem shows_next {p : Nat} {ρ : Nat → Nat} {t : State} {S : Start} {inputs : Nat → Input} {k n : Nat}
    {i : Input} (R : Running p ρ S inputs k n) (W : Rolled p ρ (Dragster.run S inputs k) i.fire)
    (same : ∀ j, j ∈ [13, 40 + p, 51 + p, 53 + p, 55 + p, 58 + p, 64 + p, 66 + p, 78 + p, 82 + p, 84 + p] →
      t.ram j = ρ j)
    (hheld : t.ram (86 + p) = bif i.left then 0 else 4)
    (hearly : (Dragster.run S inputs k).car.held = true → i.left = false → ρ 13 = 0)
    (hcc : t.ram (76 + p) =
      (if ((Dragster.run S inputs k).car.held && !i.left) = true
        then min ((Dragster.run S inputs k).car.gear + 1) 4 else (Dragster.run S inputs k).car.gear) +
      128 * (if ((Dragster.run S inputs k).car.held && !i.left) = true then false
        else if (i.left && !(Dragster.run S inputs k).car.held) = true then true
        else (Dragster.run S inputs k).car.clutch).toNat) :
    Shows t.ram p (Dragster.run S (withInput inputs k i) (k + 1)) := by
  simp only [List.forall_mem_cons] at same
  obtain ⟨s13, s40, s51, s53, s55, s58, s64, s66, s78, s82, s84, _⟩ := same
  have hk := R.clock
  have hg := R.gear
  rw [step_eq R W]
  refine ⟨rfl, ?_, ?_, s40, hcc, hheld, s64, by rw [s58, s66]; exact W.dist, by rw [s58]; exact W.pos, ?_,
    by rw [s78]; exact R.notBlown, by rw [s82]; exact R.notDone, by rw [s84]; exact R.noPicture⟩
  · show (_ && decide (ρ 13 ≠ 0)) = false
    cases h1 : (Dragster.run S inputs k).car.held <;> cases h2 : i.left <;> simp
    exact hearly h1 h2
  · have (b : Bool) : (if b = true then min ((Dragster.run S inputs k).car.gear + 1) 4
        else (Dragster.run S inputs k).car.gear) ≤ 4 := by cases b <;> simp <;> omega
    exact this _
  · unfold ClockIs ClockValid time at hk ⊢
    rw [s13, s51, s53, s55]; exact hk

theorem shift_stage {p : Nat} (hp : p < 2) {s : State} (hs : SRel s.ram (at' 0xF43B p) s) (hb : s.Bytes)
    (C : Common p s.ram) (E : Engine p s.ram)
    (st : s.ram (84 + p) ≠ 0 ∨ ∃ S inputs k n fire, Running p s.ram S inputs k n ∧
      Rolled p s.ram (Dragster.run S inputs k) fire) : Go s := by
  refine seg_sound safe_special (shift_ok p hp) hs hb (safe_special _ (by rw [hs.pc]; rfl)) ?_
  -- it is enough to describe player p's lane afterwards
  have key : ∀ q : Post, q.at_ = at' 0xF466 p → (∀ i, i ∈ 1 :: 13 :: 57 :: (40 + p) :: (82 + p) :: laneCells (1 - p) → i ∈ q.same keep) →
      ∀ t, q.Holds keep s.ram t → t.Bytes → t.ram (76 + p) ∈ gearCells →
      (t.ram (84 + p) ≠ 0 ∨ Live t.ram p ((s.ram 1 + 2) % 256) (s.ram 13 - 2)) → Go t := by
    intro q hq sub t h hbt hcc hl
    simp only [List.forall_mem_cons] at sub
    obtain ⟨s1, s13, s57, s40, s82, sl⟩ := sub
    refine go_466 hp (hq ▸ h.at_) hbt ((C.next h ?_ (by rw [h.same _ s57]; exact id)).world hp ?_)
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact s1
      · rcases List.mem_cons.mp hi with rfl | hi
        · exact s13
        · exact sl i hi
    · rw [h.same _ s1, h.same _ s13]
      exact ⟨by rw [h.same _ s40]; exact E.rpm, fun _ => hcc, hl.imp (fun h => .inr (.inl h)) id,
        fun h0 => absurd (by rw [h.same _ s82]; exact E.notDone) h0⟩
  have hc := E.cc
  have hclutch := clutch_cell _ hc
  have hup := up_cell _ hc
  have h4 := and4 (s.ram (45 + p)) (hb.ram _)
  -- the live case, for any input `left` that explains the new cells
  have live : ∀ (q : Post) (t : State), q.Holds keep s.ram t → ∀ left : Bool,
      (∀ i, i ∈ [13, 40 + p, 51 + p, 53 + p, 55 + p, 58 + p, 64 + p, 66 + p, 78 + p, 82 + p, 84 + p] →
        i ∈ q.same keep) → t.ram (86 + p) = (bif left then 0 else 4) →
      (∀ (g : Nat) (cl held : Bool), g ≤ 4 → s.ram (76 + p) = g + 128 * cl.toNat →
        s.ram (86 + p) = (bif held then 0 else 4) →
        (held = true → left = false → s.ram 13 = 0) ∧
        t.ram (76 + p) = (if (held && !left) = true then min (g + 1) 4 else g) +
          128 * (if (held && !left) = true then false else if (left && !held) = true then true else cl).toNat) →
      (t.ram (84 + p) ≠ 0 ∨ Live t.ram p ((s.ram 1 + 2) % 256) (s.ram 13 - 2)) := by
    intro q t h left sub hheld hnew
    rcases st with hpic | ⟨S, inputs, k, n, fire, R, W⟩
    · left
      rw [h.same _ (sub _ (by simp))]; exact hpic
    · right
      obtain ⟨h1, h2⟩ := hnew _ _ _ R.gear R.cc R.held
      refine ⟨S, withInput inputs k ⟨fire, left⟩, k + 1, ?_, ?_,
        shows_next (i := ⟨fire, left⟩) R W (fun j hj => h.same j (sub j hj)) hheld h1 h2⟩
      · have := R.frame; unfold Start.frameAt at this ⊢; omega
      · have := R.count; unfold Start.countdownAt at this ⊢; omega
  intro q hq t h hbt
  have hn := h.needs'
  have hset := h.sets'
  simp only [shiftPosts, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- the stick did not move
    simp only [stickE, clutchE, upE] at hn hset
    sem at hn; sem at hset
    unfold Mos.cmpDiff at hn
    have h86 : s.ram (86 + p) < 256 := hb.ram _
    have hsame : t.ram (76 + p) = s.ram (76 + p) := h.same _ (by mem hp)
    refine key _ rfl (by mem hp) t h hbt (by rw [hsame]; exact hc) ?_
    refine live _ t h (decide (s.ram (45 + p) &&& 4 = 0)) (by mem hp) ?_ ?_
    · rw [hset]; rcases h4 with h | h <;> rw [h] <;> rfl
    · intro g cl held hg h76 h86'
      rw [hsame, h76]
      rcases h4 with h | h <;> rw [h] at hn ⊢ <;> cases held <;> simp at h86' ⊢ <;> omega
  · -- pressed
    simp only [stickE, clutchE, upE] at hn hset
    sem at hn; sem at hset
    unfold Mos.cmpDiff at hn
    refine key _ rfl (by mem hp) t h hbt (by rw [hset.2]; exact hclutch.2) ?_
    refine live _ t h true (by mem hp) ?_ ?_
    · rw [hset.1]; rcases h4 with h | h
      · exact h
      · rw [h] at hn; omega
    · intro g cl held hg h76 h86'
      rw [hset.2, hclutch.1, h76]
      have h0 : s.ram (45 + p) &&& 4 = 0 := by
        rcases h4 with h | h
        · exact h
        · rw [h] at hn; omega
      rw [h0, h86'] at hn
      cases held
      · cases cl <;> simp <;> omega
      · simp at hn
  · -- impossible
    exfalso
    simp only [clutchE] at hn
    sem at hn
    rw [hclutch.1] at hn
    omega
  · refine key _ rfl (by mem hp) t h hbt ?_ (.inl ?_) <;> sem at hset
    · rw [hset.2.2]; decide
    · rw [hset.2.1]; decide
  · simp only [upE] at hn hset
    sem at hn; sem at hset
    refine key _ rfl (by mem hp) t h hbt ?_ (.inl ?_)
    · rw [hset.2.2]; exact hup.2 hn.1
    · rw [hset.2.1]; decide
  · -- released, already in the top gear
    simp only [stickE, clutchE, upE] at hn hset
    sem at hn; sem at hset
    unfold Mos.cmpDiff at hn
    refine key _ rfl (by mem hp) t h hbt (by rw [hset.2]; decide) ?_
    refine live _ t h false (by mem hp) ?_ ?_
    · rw [hset.1]; rcases h4 with h | h
      · rw [h] at hn; omega
      · exact h
    · intro g cl held hg h76 h86'
      refine ⟨fun _ _ => hn.2.1, ?_⟩
      rw [hset.2]
      rw [hup.1, h76] at hn
      have h0 : s.ram (45 + p) &&& 4 = 4 := by
        rcases h4 with h | h
        · rw [h] at hn; omega
        · exact h
      rw [h0, h86'] at hn
      cases held
      · simp at hn
      · cases cl <;> simp at hn ⊢ <;> omega
  · -- released
    simp only [stickE, clutchE, upE] at hn hset
    sem at hn; sem at hset
    unfold Mos.cmpDiff at hn
    refine key _ rfl (by mem hp) t h hbt (by rw [hset.2]; exact hup.2 hn.1) ?_
    refine live _ t h false (by mem hp) ?_ ?_
    · rw [hset.1]; rcases h4 with h | h
      · rw [h] at hn; omega
      · exact h
    · intro g cl held hg h76 h86'
      refine ⟨fun _ _ => hn.2.1, ?_⟩
      rw [hset.2, hup.1, h76]
      rw [hup.1, h76] at hn
      have h0 : s.ram (45 + p) &&& 4 = 4 := by
        rcases h4 with h | h
        · rw [h] at hn; omega
        · exact h
      rw [h0, h86'] at hn
      cases held
      · simp at hn
      · cases cl <;> simp at hn ⊢ <;> omega

end Dragster.Cartridge
