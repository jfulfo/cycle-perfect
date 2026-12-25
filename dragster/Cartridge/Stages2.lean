import Cartridge.Stages

/-! # The earlier stages: speed, engine, position, clock -/

namespace Dragster.Cartridge
open Dragster Sym Mos Atari

/-! ### Speed -/

/-- The program's rotations compute the rules' speed limit. -/
theorem limit_ev : ∀ a, a < 32 → ∀ g, g < 4 →
    (rotE g (.lit a) (.lit (Mos.cmpCarry a 20).toNat)).ev (fun _ => 0) = speedLimit a (g + 1) := by
  decide +kernel

theorem rotE_ev : ∀ n (ρ : Nat → Nat) a c,
    (rotE n a c).ev ρ = (rotE n (.lit (a.ev ρ)) (.lit (c.ev ρ))).ev (fun _ => 0) := by
  intro n
  induction n with
  | zero => intro ρ a c; rfl
  | succ n ih =>
    intro ρ a c
    rw [rotE, rotE, ih ρ]
    exact (ih (fun _ => 0) (.bi .shl (.lit _) (.lit _)) (.un .bit7 (.lit _))).symm

theorem limitE_ev {ρ : Nat → Nat} {p g : Nat} (h : ρ (40 + p) < 32) (hg : g < 4) :
    (limitE p (g + 1)).ev ρ = speedLimit (ρ (40 + p)) (g + 1) := by
  rw [← limit_ev _ h g hg, limitE, rotE_ev]; rfl

/-- `ram` at `$F401`: clock, position and engine done. -/
structure Revved (p g : Nat) (ram : Nat → Nat) (r : Race) (fire : Bool) : Prop where
  gear : g = effective r.car
  alive : ¬ 32 ≤ throttle (ram 1) (effective r.car) fire r.car.rpm
  rpm : ram (40 + p) = throttle (ram 1) (effective r.car) fire r.car.rpm
  speed : ram (64 + p) = r.car.speed
  dist : ram (58 + p) * 256 + ram (66 + p) = r.dist + r.car.speed
  pos : ram (58 + p) ≤ 96
  notOver : ¬ (r.car.speed ≠ 0 ∧ finishPosition < (r.dist + r.car.speed) / 256)

theorem not_finish {s : State} {σ : SState} (hs : SRel s.ram σ s) (n : Nat) (e : σ.pc = n)
    (h : special n = false) : Safe s :=
  safe_special _ (by rw [hs.pc, e]; exact h)

theorem speedLimit_zero : ∀ g, g < 5 → speedLimit 0 g = 0 := by decide

theorem pull_stage {p g : Nat} (hp : p < 2) (hg : g < 5) {s : State} (hs : SRel s.ram (atY 0xF401 p g) s)
    (hb : s.Bytes) (C : Common p s.ram) (E : Engine p s.ram)
    (st : s.ram (84 + p) ≠ 0 ∨ ∃ S inputs k n fire, Running p s.ram S inputs k n ∧
      Revved p g s.ram (Dragster.run S inputs k) fire) : Go s := by
  refine seg_sound safe_special (pull_ok p hp g hg) hs hb (not_finish hs 0xF401 rfl (by decide)) ?_
  -- a common way to finish each case
  have key : ∀ q : Post, q.at_ = at' 0xF43B p →
      (∀ i, i ∈ 1 :: 13 :: laneCells (1 - p) → i ∈ q.same keep) →
      (∀ i, i ∈ [1, 13, 51 + p, 53 + p, 55 + p, 78 + p, 82 + p, 84 + p, 86 + p] → i ∈ q.same keep) →
      (∀ i, i ∈ [57, 76 + p, 58 + p, 66 + p] → i ∈ q.same keep) →
      ∀ t, q.Holds keep s.ram t → t.Bytes → t.ram (40 + p) < 32 →
      (s.ram (78 + p) = 0 → t.ram (40 + p) = (pulled g (s.ram (40 + p)) (s.ram (64 + p))).1 ∧
        t.ram (64 + p) = (pulled g (s.ram (40 + p)) (s.ram (64 + p))).2) → Go t := by
    intro q hq s1 s2 s3 t h hbt hr hl
    simp only [List.forall_mem_cons] at s3
    obtain ⟨a1, a2, a3, a4, _⟩ := s3
    refine shift_stage hp (hq ▸ h.at_) hbt (C.next h s1 (by rw [h.same _ a1]; exact id))
      ⟨hr, by rw [h.same _ a2]; exact E.cc, by rw [h.same _ (s2 (82 + p) (by simp))]; exact E.notDone⟩ ?_
    rcases st with hpic | ⟨S, inputs, k, n, fire, R, W⟩
    · left; rw [h.same _ (s2 _ (by simp))]; exact hpic
    · right
      obtain ⟨e1, e2⟩ := hl R.notBlown
      have e0 := h.same 1 (s2 1 (by simp))
      refine ⟨S, inputs, k, n, fire, R.next h s2 (h.same _ a2), ?_, ?_, ?_, ?_, ?_, W.notOver⟩
      · rw [e0]; exact W.alive
      · rw [e0, e1, W.gear, W.rpm, W.speed]
      · rw [e0, e2, W.gear, W.rpm, W.speed]
      · rw [h.same _ a3, h.same _ a4]; exact W.dist
      · rw [h.same _ a3]; exact W.pos
  have hv : s.ram (64 + p) < 256 := hb.ram _
  have hr := E.rpm
  intro q hq t h hbt
  match g, hg with
  | 0, _ =>
    simp only [pullPosts, List.mem_singleton] at hq
    subst hq
    have e1 := h.same (40 + p) (by mem hp)
    have e2 := h.same (64 + p) (by mem hp)
    exact key _ rfl (by mem hp) (by mem hp) (by mem hp) t h hbt (by omega) fun _ => by simp [pulled, e1, e2]
  | g + 1, hg =>
    have hn := h.needs'
    have hset := h.sets'
    have hlim := limitE_ev (p := p) hr (show g < 4 by omega)
    have hle : speedLimit (s.ram (40 + p)) (g + 1) ≤ 252 := speedLimit_le _ hr _ hg
    have hz : s.ram (40 + p) = 0 → speedLimit (s.ram (40 + p)) (g + 1) = 0 := fun h => by
      rw [h]; exact speedLimit_zero _ hg
    simp only [pullPosts, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      sem at hn <;> sem at hset <;>
      simp only [hlim, Mos.cmpDiff, Mos.subVal, Mos.addVal, Mos.inc, Mos.dec] at hn hset <;>
      generalize hL : speedLimit (s.ram (40 + p)) (g + 1) = L at hn hle hz
    · have e1 := h.same (40 + p) (by mem hp)
      have e2 := h.same (64 + p) (by mem hp)
      refine key _ rfl (by mem hp) (by mem hp) (by mem hp) t h hbt (by omega) fun _ => ?_
      simp only [pulled, hL]
      constructor
      · rw [ite_eq_right (by omega)]; exact e1
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact e2
    · have e1 := h.same (40 + p) (by mem hp)
      refine key _ rfl (by mem hp) (by mem hp) (by mem hp) t h hbt (by omega) fun _ => ?_
      simp only [pulled, hL]
      constructor
      · rw [ite_eq_right (by omega)]; exact e1
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), hset]; omega
    · have e1 := h.same (40 + p) (by mem hp)
      exact key _ rfl (by mem hp) (by mem hp) (by mem hp) t h hbt (by omega) fun h0 => absurd h0 hn.1
    · refine key _ rfl (by mem hp) (by mem hp) (by mem hp) t h hbt (by omega) fun _ => ?_
      simp only [pulled, hL]
      constructor
      · rw [ite_eq_left (by omega), hset.2]; omega
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), hset.1]; omega
    · omega
    · have e1 := h.same (40 + p) (by mem hp)
      refine key _ rfl (by mem hp) (by mem hp) (by mem hp) t h hbt (by omega) fun _ => ?_
      simp only [pulled, hL]
      constructor
      · rw [ite_eq_right (by omega)]; exact e1
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), hset]; omega

/-! ### Engine -/

/-- `ram` at `$F3E3`: the throttle has been applied, but not yet checked. -/
structure Throttled (p g : Nat) (ram : Nat → Nat) (r : Race) (fire : Bool) : Prop where
  gear : g = effective r.car
  update : ram 1 &&& rpmMask g = 0
  small : r.car.rpm < 32
  rpm : ram (40 + p) = if fire then r.car.rpm + rpmStep g else (r.car.rpm + 256 - rpmStep g) % 256
  speed : ram (64 + p) = r.car.speed
  dist : ram (58 + p) * 256 + ram (66 + p) = r.dist + r.car.speed
  pos : ram (58 + p) ≤ 96
  notOver : ¬ (r.car.speed ≠ 0 ∧ finishPosition < (r.dist + r.car.speed) / 256)

theorem rpmStep_le (g : Nat) : 1 ≤ rpmStep g ∧ rpmStep g ≤ 3 := by
  unfold rpmStep; split <;> omega

theorem blow_stage {p g : Nat} (hp : p < 2) (hg : g < 5) {s : State} (hs : SRel s.ram (atY 0xF3E3 p g) s)
    (hb : s.Bytes) (C : Common p s.ram) (hcc : s.ram (76 + p) ∈ gearCells)
    (h82 : s.ram (82 + p) = 0)
    (st : s.ram (84 + p) ≠ 0 ∨ ∃ S inputs k n fire, Running p s.ram S inputs k n ∧
      Throttled p g s.ram (Dragster.run S inputs k) fire) : Go s := by
  refine seg_sound safe_special (blow_ok p hp g hg) hs hb (not_finish hs 0xF3E3 rfl (by decide)) ?_
  have hby : s.ram (40 + p) < 256 := hb.ram _
  have hst := rpmStep_le g
  intro q hq t h hbt
  have hn := h.needs'
  have hset := h.sets'
  simp only [blowPosts, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> sem at hn <;> sem at hset
  · -- below zero: zero
    refine pull_stage hp hg h.at_ hbt (C.next h (by mem hp) (by rw [h.same 57 (by mem hp)]; exact id))
      ⟨by omega, by rw [h.same (76 + p) (by mem hp)]; exact hcc, by rw [h.same (82 + p) (by mem hp)]; exact h82⟩ ?_
    rcases st with hpic | ⟨S, inputs, k, n, fire, R, W⟩
    · left; rw [h.same (84 + p) (by mem hp)]; exact hpic
    · right
      have hr := W.rpm
      have hsm := W.small
      have e0 := h.same 1 (by mem hp)
      have hthr : throttle (s.ram 1) (effective (Dragster.run S inputs k).car) fire
          (Dragster.run S inputs k).car.rpm = 0 := by
        rw [← W.gear]; unfold throttle; rw [ite_eq_left W.update]
        cases fire <;> simp at hr ⊢ <;> omega
      refine ⟨S, inputs, k, n, fire, R.next h (by mem hp) (h.same _ (by mem hp)), W.gear, ?_, ?_, ?_, ?_, ?_, W.notOver⟩
      · rw [e0, hthr]; decide
      · rw [e0, hthr]; exact hset
      · rw [h.same (64 + p) (by mem hp)]; exact W.speed
      · rw [h.same (58 + p) (by mem hp), h.same (66 + p) (by mem hp)]; exact W.dist
      · rw [h.same (58 + p) (by mem hp)]; exact W.pos
  · -- the engine blows
    refine pull_stage hp hg h.at_ hbt (C.next h (by mem hp) (by rw [h.same 57 (by mem hp)]; exact id))
      ⟨by omega, by rw [h.same (76 + p) (by mem hp)]; exact hcc, by rw [h.same (82 + p) (by mem hp)]; exact h82⟩ (.inl ?_)
    rw [hset.2.1]; decide
  · have e40 := h.same (40 + p) (by mem hp)
    refine pull_stage hp hg h.at_ hbt (C.next h (by mem hp) (by rw [h.same 57 (by mem hp)]; exact id))
      ⟨by omega, by rw [h.same (76 + p) (by mem hp)]; exact hcc, by rw [h.same (82 + p) (by mem hp)]; exact h82⟩ ?_
    rcases st with hpic | ⟨S, inputs, k, n, fire, R, W⟩
    · left; rw [h.same (84 + p) (by mem hp)]; exact hpic
    · right
      have hr := W.rpm
      have hsm := W.small
      have e0 := h.same 1 (by mem hp)
      have hthr : throttle (s.ram 1) (effective (Dragster.run S inputs k).car) fire
          (Dragster.run S inputs k).car.rpm = s.ram (40 + p) := by
        rw [← W.gear]; unfold throttle; rw [ite_eq_left W.update]
        cases fire <;> simp at hr ⊢ <;> omega
      refine ⟨S, inputs, k, n, fire, R.next h (by mem hp) (h.same _ (by mem hp)), W.gear, ?_, ?_, ?_, ?_, ?_, W.notOver⟩
      · rw [e0, hthr]; omega
      · rw [e0, hthr]; exact e40
      · rw [h.same (64 + p) (by mem hp)]; exact W.speed
      · rw [h.same (58 + p) (by mem hp), h.same (66 + p) (by mem hp)]; exact W.dist
      · rw [h.same (58 + p) (by mem hp)]; exact W.pos

/-- `ram` at `$F3A0`: clock and position done. -/
structure Moved (p : Nat) (ram : Nat → Nat) (r : Race) : Prop where
  rpm : ram (40 + p) = r.car.rpm
  speed : ram (64 + p) = r.car.speed
  dist : ram (58 + p) * 256 + ram (66 + p) = r.dist + r.car.speed
  pos : ram (58 + p) ≤ 96
  notOver : ¬ (r.car.speed ≠ 0 ∧ finishPosition < (r.dist + r.car.speed) / 256)

theorem effGear_lt : ∀ c, c ∈ gearCells → effGear c < 5 := by decide

theorem effGear_eq {c : Car} (hg : c.gear ≤ 4) : effGear (c.gear + 128 * c.clutch.toNat) = effective c := by
  obtain ⟨r, g, cl, h, v⟩ := c
  simp only [effective] at hg ⊢
  match g, hg with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => cases cl <;> rfl
  | n + 5, h => omega

theorem mask_update {ρ : Nat → Nat} {g : Nat} (h : Needs ρ (maskZero g)) : ρ 1 &&& rpmMask g = 0 := by
  unfold maskZero at h
  split at h
  · rename_i h0; rw [h0]; exact Nat.and_zero _
  · sem at h; exact h

theorem throttle_stage {p : Nat} (hp : p < 2) {s : State} (hs : SRel s.ram (at' 0xF3A0 p) s)
    (hb : s.Bytes) (C : Common p s.ram) (E : Engine p s.ram)
    (st : s.ram (84 + p) ≠ 0 ∨ ∃ S inputs k n, Running p s.ram S inputs k n ∧
      Moved p s.ram (Dragster.run S inputs k)) (h57 : s.ram 57 < 128) : Go s := by
  have hs' : SRel s.ram { at' 0xF3A0 p with
      cells := [(15, some (lt p)), (76 + p, some (lt (s.ram (76 + p))))] } s := by
    refine ⟨⟨hs.regs.a, hs.regs.x, hs.regs.y, hs.regs.sp, hs.regs.c, hs.regs.z, hs.regs.d, hs.regs.n⟩, hs.pc, ?_,
      hs.facts⟩
    intro i
    have h1 := hs.ram i
    simp only [at', getCell] at h1 ⊢
    cases h15 : Nat.beq i 15 with
    | true => rw [h15] at h1; exact h1
    | false =>
      rw [h15] at h1
      simp only [Bool.cond_false] at h1 ⊢
      cases h76 : Nat.beq i (76 + p) with
      | true => rw [Nat.eq_of_beq_eq_true h76]; exact Rel.lit _
      | false => exact h1
  refine seg_sound safe_special (throttle_ok p hp _ E.cc) hs' hb (not_finish hs' 0xF3A0 rfl (by decide)) ?_
  have hcc := E.cc
  have hg := effGear_lt _ hcc
  have hr := E.rpm
  have hst := rpmStep_le (effGear (s.ram (76 + p)))
  generalize hc : s.ram (76 + p) = cc at hcc hg hst
  intro q hq t h hbt
  have hn := h.needs'
  have hset := h.sets'
  -- which cells are untouched does not depend on `cc`
  have same : ∀ i, i ∈ [1, 13, 51 + p, 53 + p, 55 + p, 58 + p, 64 + p, 66 + p, 82 + p, 84 + p, 86 + p, 78 + p] ++
      laneCells (1 - p) → t.ram i = s.ram i := by
    intro i hi
    refine h.same i ?_
    simp only [throttlePosts, List.mem_cons, List.not_mem_nil, or_false] at hq
    have two4 : ∀ (l : List Nat), l = [76 + p] ∨ l = [76 + p, 40 + p, 57] ∨ l = [76 + p, 40 + p] →
        i ∈ keep.filter fun i => !memN (l ++ []) i := by
      intro l hl
      rcases hl with rfl | rfl | rfl <;> revert i <;> mem hp
    rcases hq with rfl | rfl | rfl | rfl
    · exact two4 _ (.inl rfl)
    · exact two4 _ (.inl rfl)
    · exact two4 _ (.inr (.inl rfl))
    · exact two4 _ (.inr (.inr rfl))
  have e76 : t.ram (76 + p) = cc := by
    simp only [throttlePosts, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> exact hset.1
  have C' : (128 ≤ s.ram 57 → 128 ≤ t.ram 57) → Common p t.ram := by
    intro h57
    have e1 := same 1 (by simp)
    have e13 := same 13 (by simp)
    refine ⟨by rw [e1]; exact C.turn, ?_⟩
    rw [e1, e13]
    exact C.other.congr (fun i hi => same i (List.mem_append.mpr (.inr hi))) e13 h57
  have C' := C' (fun h => by omega)
  have R' : ∀ {S inputs k n}, Running p s.ram S inputs k n → Running p t.ram S inputs k n := by
    intro S inputs k n R
    have hk := R.clock
    refine ⟨R.racing, R.early, R.gear, by rw [same 1 (by simp)]; exact R.frame,
      by rw [same 13 (by simp)]; exact R.count, ?_, by rw [same 13 (by simp)]; exact R.ticks, R.inTime,
      by rw [e76, ← hc]; exact R.cc, by rw [same (86 + p) (by simp)]; exact R.held,
      by rw [same (78 + p) (by simp)]; exact R.notBlown, by rw [same (82 + p) (by simp)]; exact R.notDone,
      by rw [same (84 + p) (by simp)]; exact R.noPicture⟩
    unfold ClockIs ClockValid time at hk ⊢
    rw [same 13 (by simp), same (51 + p) (by simp), same (53 + p) (by simp), same (55 + p) (by simp)]; exact hk
  have hgear : ∀ {S inputs k n}, Running p s.ram S inputs k n →
      effGear cc = effective (Dragster.run S inputs k).car := by
    intro S inputs k n R
    rw [← hc, R.cc]; exact effGear_eq R.gear
  have pic : s.ram (84 + p) ≠ 0 → t.ram (84 + p) ≠ 0 := by rw [same (84 + p) (by simp)]; exact id
  simp only [throttlePosts, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · -- the engine has already blown
    sem at hn
    refine shift_stage hp h.at_ hbt C' ⟨by rw [h.same (40 + p) (by mem hp)]; exact hr, by rw [e76]; exact hcc, by rw [same (82 + p) (by simp)]; exact E.notDone⟩ (.inl ?_)
    rcases st with hpic | ⟨S, inputs, k, n, R, W⟩
    · exact pic hpic
    · exact absurd R.notBlown hn
  · -- not a frame on which the RPM changes in this gear
    sem at hn
    have e40 : t.ram (40 + p) = s.ram (40 + p) := h.same (40 + p) (by mem hp)
    refine pull_stage hp hg h.at_ hbt C' ⟨by rw [e40]; exact hr, by rw [e76]; exact hcc, by rw [same (82 + p) (by simp)]; exact E.notDone⟩ ?_
    rcases st with hpic | ⟨S, inputs, k, n, R, W⟩
    · exact .inl (pic hpic)
    · right
      have hthr : throttle (s.ram 1) (effective (Dragster.run S inputs k).car) false
          (Dragster.run S inputs k).car.rpm = s.ram (40 + p) := by
        rw [← hgear R]; unfold throttle; rw [ite_eq_right hn]; exact W.rpm.symm
      refine ⟨S, inputs, k, n, false, R' R, hgear R, ?_, ?_, ?_, ?_, ?_, W.notOver⟩
      · rw [same 1 (by simp), hthr]; omega
      · rw [same 1 (by simp), hthr]; exact e40
      · rw [same (64 + p) (by simp)]; exact W.speed
      · rw [same (58 + p) (by simp), same (66 + p) (by simp)]; exact W.dist
      · rw [same (58 + p) (by simp)]; exact W.pos
  · -- throttle
    have hu := mask_update hn
    sem at hset
    unfold Mos.addVal at hset
    refine blow_stage hp hg h.at_ hbt C' (by rw [e76]; exact hcc) (by rw [same (82 + p) (by simp)]; exact E.notDone) ?_
    rcases st with hpic | ⟨S, inputs, k, n, R, W⟩
    · exact .inl (pic hpic)
    · right
      have h40 := W.rpm
      refine ⟨S, inputs, k, n, true, R' R, hgear R, by rw [same 1 (by simp)]; exact hu, by omega, ?_, ?_, ?_, ?_, W.notOver⟩
      · rw [hset.2.1]; simp only [ite_true]; omega
      · rw [same (64 + p) (by simp)]; exact W.speed
      · rw [same (58 + p) (by simp), same (66 + p) (by simp)]; exact W.dist
      · rw [same (58 + p) (by simp)]; exact W.pos
  · -- no throttle (or the tilted car of the second game ignores it)
    have hu := mask_update hn
    sem at hset
    unfold Mos.subVal Mos.addVal at hset
    refine blow_stage hp hg h.at_ hbt C' (by rw [e76]; exact hcc) (by rw [same (82 + p) (by simp)]; exact E.notDone) ?_
    rcases st with hpic | ⟨S, inputs, k, n, R, W⟩
    · exact .inl (pic hpic)
    · right
      have h40 := W.rpm
      refine ⟨S, inputs, k, n, false, R' R, hgear R, by rw [same 1 (by simp)]; exact hu, by omega, ?_, ?_, ?_, ?_, W.notOver⟩
      · rw [hset.2]; simp; omega
      · rw [same (64 + p) (by simp)]; exact W.speed
      · rw [same (58 + p) (by simp), same (66 + p) (by simp)]; exact W.dist
      · rw [same (58 + p) (by simp)]; exact W.pos

end Dragster.Cartridge
