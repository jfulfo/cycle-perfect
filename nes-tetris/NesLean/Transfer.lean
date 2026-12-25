/-
  From the tracked console (NesLean/Track.lean) to all consoles that it stands for, for whole input sequences.
-/
import NesLean.Track
import NesLean.Segments
set_option linter.unusedSectionVars false
namespace NES
open Replay

theorem Sys.raise_keep (s : Sys) (f : Fault) : (s.raise f).ram = s.ram := by unfold Sys.raise; split <;> rfl

abbrev Tracked := Core Tr

namespace Tr
open Sim (To)
/-- the console inside -/
@[inline] def mach (t : Tracked) : Machine :=
  { a := t.a, x := t.x, y := t.y, s := t.s, p := t.p, early := t.early, pc := t.pc, bus := t.bus.sys }
/-- the same marks, another console state -/
@[inline] def put (t : Tracked) (m : Machine) : Tracked :=
  { a := m.a, x := m.x, y := m.y, s := m.s, p := m.p, early := m.early, pc := m.pc, bus := { t.bus with sys := m.bus } }

/-- after an instruction at `pc` -/
@[inline] def fin (pc : UInt16) (b : Bool) (t : Tracked) : Tracked :=
  if b then t else put t (Machine.markVague (mach t) (t.bus.sys.peek pc))

/-- One step, as `Machine.step`.  Code outside the ROM counts as the use of an unknown byte. -/
def step (t : Tracked) : Tracked :=
  if t.pc < 0x8000 || t.pc + 1 < 0x8000 then { t with bus := { t.bus with hit := true } }
  else if t.p &&& 4 == 0 then put t { mach t with bus := t.bus.sys.raise .irqOpen }
  else if t.bus.sys.nmi ≥ 2 + (t.early &&& t.bus.sys.rule) then
    if t.bus.sys.vague &&& 7 != 0 then put t { mach t with bus := t.bus.sys.raise .vague }
    else Core.nmi (put t { mach t with bus := { t.bus.sys with nmi := 0 } })
  else if t.bus.sys.vague == 0 then
    let pc := t.pc
    let t := Core.step t
    fin pc (t.bus.sys.vague == 0) t
  else
    let t := put t (Machine.checkVague (mach t))
    let pc := t.pc
    let t := Core.step t
    fin pc (t.bus.sys.vague &&& 128 == 0) t

variable {u : ByteArray}
abbrev Like (u : ByteArray) (m : Machine) (t : Tracked) : Prop := Same (Rel u) m t

/-- the console state `n` with the RAM `r` -/
abbrev wr (n : Machine) (r : ByteArray) : Machine := { n with bus := n.bus.withRam r }

theorem like_iff {m : Machine} {t : Tracked} : Like u m t ↔ ∃ r, m = wr (mach t) r ∧ Agree u t.bus.un r t.bus.sys.ram := by
  constructor
  · rintro ⟨⟨r, h1, h2⟩, h3⟩; exact ⟨r, by rw [h3, h1]; rfl, h2⟩
  · rintro ⟨r, h1, h2⟩; subst h1; exact ⟨⟨r, rfl, h2⟩, rfl⟩

/-- a change of the console state that leaves the RAM alone -/
theorem like_put {t : Tracked} {r : ByteArray} (ha : Agree u t.bus.un r t.bus.sys.ram) (n : Machine) (hn : n.bus.ram = t.bus.sys.ram) :
    Like u (wr n r) (put t n) :=
  ⟨⟨r, rfl, by show Agree u t.bus.un r n.bus.ram; rw [hn]; exact ha⟩, rfl⟩

theorem peek_rom (s : Sys) (r : ByteArray) (a : UInt16) (h : ¬ a < 0x8000) : (s.withRam r).peek a = s.peek a := by
  have : ¬ a < 0x2000 := fun h' => h (UInt16.lt_trans h' (by decide))
  unfold Sys.peek; rw [ite_eq_right this, ite_eq_right this]; rfl

theorem mark_wr (n : Machine) (r : ByteArray) (op : UInt8) :
    Machine.markVague (wr n r) op = wr (Machine.markVague n op) r ∧ (Machine.markVague n op).bus.ram = n.bus.ram := by
  unfold Machine.markVague
  split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · refine ⟨?_, Sys.raise_keep ..⟩
      show { n with bus := (n.bus.withRam r).raise .vague } = { n with bus := (n.bus.raise .vague).withRam r }
      rw [Sys.raise_ram]

theorem check_wr (n : Machine) (r : ByteArray) (h1 : ¬ n.pc < 0x8000) (h2 : ¬ n.pc + 1 < 0x8000) :
    Machine.checkVague (wr n r) = wr (Machine.checkVague n) r ∧ (Machine.checkVague n).bus.ram = n.bus.ram ∧
      (Machine.checkVague n).pc = n.pc := by
  unfold Machine.checkVague
  show (if (((n.bus.withRam r).peek n.pc == 0x29) && ((n.bus.withRam r).peek (n.pc + 1) &&& 0x7F == 0)) = true then _ else _) = _ ∧ _
  dsimp only
  rw [peek_rom _ r _ h1, peek_rom _ r _ h2]
  split
  · exact ⟨rfl, rfl, rfl⟩
  · show (if (Machine.uses _ &&& n.bus.vague != 0) = true then _ else _) = _ ∧ _
    split
    · refine ⟨?_, Sys.raise_keep .., rfl⟩
      show { n with bus := (n.bus.withRam r).raise .vague } = { n with bus := (n.bus.raise .vague).withRam r }
      rw [Sys.raise_ram]
    · exact ⟨rfl, rfl, rfl⟩

theorem fin_like {m : Machine} {t : Tracked} (h : To (Rel u) bad m t) (pc : UInt16) (hp : ¬ pc < 0x8000) (b : Bool) :
    To (Rel u) bad (if b then m else Machine.markVague m (m.bus.peek pc)) (fin pc b t) := by
  unfold fin
  cases b with
  | true => exact h
  | false =>
    rcases h with h | h
    · obtain ⟨r, rfl, ha⟩ := like_iff.1 h
      left
      show Like u (Machine.markVague (wr (mach t) r) ((t.bus.sys.withRam r).peek pc)) _
      rw [peek_rom _ _ _ hp, (mark_wr _ _ _).1]
      exact like_put ha _ (mark_wr _ r _).2
    · exact .inr h

theorem fin_bad {t : Tracked} (pc : UInt16) (b : Bool) (h : bad t.bus) : bad (fin pc b t).bus := by
  cases b
  · exact h
  · exact h

theorem vague_eq {m : Machine} {t : Tracked} (h : Like u m t) : m.bus.vague = t.bus.sys.vague := by
  obtain ⟨r, rfl, _⟩ := like_iff.1 h; rfl

/-- **one step** -/
theorem step_like {m : Machine} {t : Tracked} (h : Like u m t) : To (Rel u) bad (Machine.step m) (step t) := by
  obtain ⟨r, rfl, ha⟩ := like_iff.1 h
  unfold step
  by_cases hp : (decide (t.pc < 0x8000) || decide (t.pc + 1 < 0x8000)) = true
  · rw [ite_eq_left hp]; exact .inr rfl
  rw [ite_eq_right hp]
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hp
  unfold Machine.step
  show To _ _ (if (t.p &&& 4 == 0) = true then _ else if t.bus.sys.nmi ≥ 2 + (t.early &&& t.bus.sys.rule) then
    if (t.bus.sys.vague &&& 7 != 0) = true then _ else _ else if (t.bus.sys.vague == 0) = true then _ else _) _
  split
  · left
    have := like_put ha { mach t with bus := t.bus.sys.raise .irqOpen } (Sys.raise_keep ..)
    show Like u { mach t with bus := (t.bus.sys.withRam r).raise .irqOpen } _
    rw [Sys.raise_ram]; exact this
  split
  · split
    · left
      have := like_put ha { mach t with bus := t.bus.sys.raise .vague } (Sys.raise_keep ..)
      show Like u { mach t with bus := (t.bus.sys.withRam r).raise .vague } _
      rw [Sys.raise_ram]; exact this
    · exact (sim u).nmi (like_put ha { mach t with bus := { t.bus.sys with nmi := 0 } } rfl)
  split
  · have k := (sim u).step h
    dsimp only
    have k2 := fin_like k t.pc hp.1 ((Core.step t).bus.sys.vague == 0)
    rcases k with k1 | k1
    · rw [← vague_eq k1] at k2 ⊢; exact k2
    · right
      exact fin_bad _ _ k1
  · obtain ⟨c1, c2, c3⟩ := check_wr (mach t) r hp.1 hp.2
    dsimp only
    have h' : Like u (Machine.checkVague (wr (mach t) r)) (put t (Machine.checkVague (mach t))) := by rw [c1]; exact like_put ha _ c2
    have k := (sim u).step h'
    have epc : (put t (Machine.checkVague (mach t))).pc = t.pc := c3
    have epc' : (Machine.checkVague (wr (mach t) r)).pc = t.pc := by rw [c1]; exact c3
    have k2 := fin_like k t.pc hp.1 ((Core.step (put t (Machine.checkVague (mach t)))).bus.sys.vague &&& 128 == 0)
    rw [epc]
    show To _ _ (if ((Core.step (Machine.checkVague (wr (mach t) r))).bus.vague &&& 128 == 0) = true then _ else
      Machine.markVague _ ((Core.step (Machine.checkVague (wr (mach t) r))).bus.peek (Machine.checkVague (wr (mach t) r)).pc)) _
    rw [epc']
    rcases k with k1 | k1
    · rw [← vague_eq k1] at k2 ⊢; exact k2
    · right
      exact fin_bad _ _ k1

/-! ### Whole pictures -/

/-- $33 is known, or the console is not in the wait loop (which reads it) -/
@[inline] def known33 (t : Tracked) : Bool := t.bus.un.get! 0x33 == 0 || !(t.pc == 0xAA37 || t.pc == 0xAA4D)

theorem waits_like {m : Machine} {t : Tracked} (h : Like u m t) (h33 : known33 t = true) : waits m = waits (mach t) := by
  obtain ⟨r, rfl, ha⟩ := like_iff.1 h
  unfold waits
  by_cases hp : (t.pc == 0xAA37 || t.pc == 0xAA4D) = true
  · have e : (t.bus.sys.withRam r).peek 0x33 = t.bus.sys.peek 0x33 := by
      unfold known33 at h33; rw [hp, Bool.not_true, Bool.or_false, beq_iff_eq] at h33
      show r.get! 0x33 = t.bus.sys.ram.get! 0x33; exact ha.2 _ h33
    have q : ¬ t.pc < 0x8000 ∧ ¬ t.pc + 1 < 0x8000 ∧ ¬ t.pc + 2 < 0x8000 ∧ ¬ t.pc + 3 < 0x8000 := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hp
      rcases hp with e | e <;> rw [e] <;> decide
    show (_ && _ && _ && _ && _ && _ && _ && _ && ((t.bus.sys.withRam r).peek t.pc == _) && ((t.bus.sys.withRam r).peek (t.pc + 1) == _) &&
      ((t.bus.sys.withRam r).peek (t.pc + 2) == _) && ((t.bus.sys.withRam r).peek (t.pc + 3) == _) && ((t.bus.sys.withRam r).peek 0x33 == _)) = _
    rw [e, peek_rom _ _ _ q.1, peek_rom _ _ _ q.2.1, peek_rom _ _ _ q.2.2.1, peek_rom _ _ _ q.2.2.2]; rfl
  · have hp : (t.pc == 0xAA37 || t.pc == 0xAA4D) = false := by simpa using hp
    show ((t.pc == 0xAA37 || t.pc == 0xAA4D) && _ && _ && _ && _ && _ && _ && _ && _ && _ && _ && _ && _) =
      ((t.pc == 0xAA37 || t.pc == 0xAA4D) && _ && _ && _ && _ && _ && _ && _ && _ && _ && _ && _ && _)
    rw [hp]; rfl

section
variable (ok : Machine → Bool) (mask : Machine → Nat) (okT : Tracked → Bool)

/-- what a check of the tracked console must say about the consoles it stands for -/
def Sees : Prop := ∀ t, okT t = true → t.bus.hit = false ∧ known33 t = true ∧
  ∀ u m, Like u m t → ok m = true ∧ mask m = mask (mach t)

/-- `goF` for the tracked console -/
@[specialize] def goT (k : Nat) (t : Tracked) (acc : Nat) : Option (Tracked × Nat) :=
  match k with
  | 0 => none
  | k + 1 =>
    if okT t then
      let acc := acc ||| mask (mach t)
      if t.bus.sys.due == 1 then some (t, acc)
      else
        let n := roundsOf (k + 1) (mach t)
        if n = 0 then goT k (step t) acc
        else goT (k + 1 - 2 * n) (put t (after (mach t) (18 * UInt32.ofNat n))) acc
    else none
termination_by k
decreasing_by all_goals omega

theorem goT_hit (S : Sees ok mask okT) (k : Nat) (t : Tracked) (acc : Nat) (h : t.bus.hit = true) : goT mask okT k t acc = none := by
  unfold goT; split
  · rfl
  · rw [ite_eq_right]; intro h'; rw [(S t h').1] at h; cases h

theorem goT_sound (S : Sees ok mask okT) (k : Nat) : ∀ (t : Tracked) (m : Machine) (acc : Nat) (r : Tracked × Nat), Like u m t →
    goT mask okT k t acc = some r → ∃ m', goF ok mask k m acc = some (m', r.2) ∧ Like u m' r.1 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro t m acc r h e
    unfold goT at e
    split at e
    · cases e
    next k =>
    split at e
    case isFalse => cases e
    next hok =>
    obtain ⟨_, h33, s3⟩ := S t hok
    obtain ⟨o1, o2⟩ := s3 u m h
    have ed : Machine.due m = (t.bus.sys.due == 1) := by obtain ⟨r, rfl, _⟩ := like_iff.1 h; rfl
    have er : roundsOf (k + 1) m = roundsOf (k + 1) (mach t) := by
      unfold roundsOf; rw [waits_like h h33]; obtain ⟨r, rfl, _⟩ := like_iff.1 h; rfl
    unfold goF
    rw [ite_eq_left o1, o2, ed, er]
    dsimp only at e ⊢
    split at e
    · next hd => rw [ite_eq_left hd]; cases e; exact ⟨m, rfl, h⟩
    next hd =>
    rw [ite_eq_right hd]
    split at e
    · next hn =>
      rw [ite_eq_left hn]
      rcases step_like h with q | q
      · exact ih k (by omega) _ _ _ _ q e
      · rw [goT_hit ok mask okT S _ _ _ q] at e; cases e
    · next hn =>
      rw [ite_eq_right hn]
      refine ih _ (by omega) _ _ _ _ ?_ e
      obtain ⟨r, rfl, ha⟩ := like_iff.1 h
      exact like_put ha (after (mach t) _) rfl

@[inline] def latch (t : Tracked) (i : UInt8) : Tracked := put t (Machine.latch (mach t) i)

theorem latch_like {m : Machine} {t : Tracked} (h : Like u m t) (i : UInt8) : Like u (Machine.latch m i) (latch t i) := by
  obtain ⟨r, rfl, ha⟩ := like_iff.1 h
  have e : Machine.latch (wr (mach t) r) i = wr (Machine.latch (mach t) i) r ∧ (Machine.latch (mach t) i).bus.ram = t.bus.sys.ram := by
    unfold Machine.latch
    dsimp only
    split
    · refine ⟨?_, Sys.raise_keep ..⟩
      show ({ mach t with bus := Sys.raise (Sys.withRam { t.bus.sys with io := { t.bus.sys.io with pad := i }, due := 0 } r) .pad } : Machine) = _
      rw [Sys.raise_ram]; rfl
    · exact ⟨rfl, rfl⟩
  rw [e.1]; exact like_put ha _ e.2

@[specialize] def framesT (fuel : Nat) : List UInt8 → Tracked → Nat → Option (Tracked × Nat)
  | [], t, acc => some (t, acc)
  | i :: is, t, acc =>
    if t.bus.sys.due == 1 then
      match goT mask okT fuel (latch t i) acc with
      | some (t', acc') => framesT fuel is t' acc'
      | none => none
    else none

theorem framesT_sound (S : Sees ok mask okT) (fuel : Nat) : ∀ (is : List UInt8) (t : Tracked) (m : Machine) (acc : Nat) (r : Tracked × Nat),
    Like u m t → framesT mask okT fuel is t acc = some r → ∃ m', framesF ok mask fuel is m acc = some (m', r.2) ∧ Like u m' r.1 := by
  intro is
  induction is with
  | nil => intro t m acc r h e; cases e; exact ⟨m, rfl, h⟩
  | cons i is ih =>
    intro t m acc r h e
    have ed : Machine.due m = (t.bus.sys.due == 1) := by obtain ⟨r, rfl, _⟩ := like_iff.1 h; rfl
    unfold framesT at e; unfold framesF
    rw [ed]
    split at e
    case isFalse => cases e
    next hd =>
    rw [ite_eq_left hd]
    split at e
    case h_2 => cases e
    next t' acc' hg =>
    obtain ⟨m', e1, h1⟩ := goT_sound ok mask okT S fuel _ _ _ _ (latch_like h i) hg
    rw [e1]; exact ih _ _ _ _ h1 e
end
end Tr
end NES
