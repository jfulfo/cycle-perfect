/-
  The replay in segments that are checked separately, in any order and at the same time.

  Segment `i` has its own input bytes and starts in state `st i`.  The check of one segment is:
  the inputs lead from `st i` to exactly `st (i + 1)`: all registers, all memories, all hardware
  counters.  The states are only hints: a wrong one makes its segment, or the one before, fail.

  `forever_of_segments`: if segment 0 starts at power-on, all segments are accepted, and the last one ends
  in the state in which segment `a` starts, then playing segments 0 .. a-1 once and segments
  a .. a+b-1 again and again never ends.
-/
import NesLean.Flat
namespace NES
open Replay

/-- more steps than any frame has -/
def frameFuel : Nat := 100000

/-- `is` leads from `A` to `B`; `ok` holds at every step; `h` collects the bits of `mask` -/
def Leads (ok : Machine → Bool) (mask : Machine → Nat) (A : Machine) (is : List UInt8) (B : Machine) (h : Nat) : Prop :=
  nes.frames ok mask frameFuel is A 0 = some (B, h)

section
variable (ok : Machine → Bool) (mask : Machine → Nat)

theorem go_acc (k : Nat) : ∀ s acc,
    nes.go ok mask k s acc = (nes.go ok mask k s 0).map fun r => (r.1, acc ||| r.2) := by
  induction k with
  | zero => intro s acc; rfl
  | succ k ih =>
    intro s acc
    unfold Clocked.go
    split
    · dsimp only
      split
      · simp only [Option.map_some, Nat.zero_or]
      · rw [ih _ (acc ||| mask s), ih _ (0 ||| mask s)]
        cases nes.go ok mask k (nes.instr s) 0 with
        | none => rfl
        | some r => simp only [Option.map_some, Nat.zero_or, Nat.or_assoc]
    · rfl

theorem frames_acc (fuel : Nat) (is : List UInt8) : ∀ s acc,
    nes.frames ok mask fuel is s acc = (nes.frames ok mask fuel is s 0).map fun r => (r.1, acc ||| r.2) := by
  induction is with
  | nil => intro s acc; simp only [Clocked.frames, Option.map_some, Nat.or_zero]
  | cons i is ih =>
    intro s acc
    unfold Clocked.frames
    split
    · rw [go_acc ok mask fuel _ acc]
      cases nes.go ok mask fuel (nes.latch s i) 0 with
      | none => rfl
      | some r =>
        simp only [Option.map_some]
        rw [ih _ (acc ||| r.2), ih _ r.2]
        cases nes.frames ok mask fuel is r.1 0 with
        | none => rfl
        | some q => simp only [Option.map_some, Nat.or_assoc]
    · rfl

theorem frames_cons (fuel : Nat) (i : UInt8) (is : List UInt8) (s : Machine) (acc : Nat) :
    nes.frames ok mask fuel (i :: is) s acc =
      if nes.due s then (nes.go ok mask fuel (nes.latch s i) acc).bind fun r => nes.frames ok mask fuel is r.1 r.2 else none := by
  conv => lhs; unfold Clocked.frames
  split
  · cases nes.go ok mask fuel (nes.latch s i) acc <;> rfl
  · rfl

theorem frames_append (fuel : Nat) (is js : List UInt8) : ∀ s acc,
    nes.frames ok mask fuel (is ++ js) s acc =
      (nes.frames ok mask fuel is s acc).bind fun r => nes.frames ok mask fuel js r.1 r.2 := by
  induction is with
  | nil => intro s acc; rfl
  | cons i is ih =>
    intro s acc
    rw [List.cons_append, frames_cons, frames_cons]
    split
    · cases nes.go ok mask fuel (nes.latch s i) acc with
      | none => rfl
      | some r => exact ih _ _
    · rfl

theorem Leads.append {A B C : Machine} {is js : List UInt8} {g h : Nat}
    (h1 : Leads ok mask A is B g) (h2 : Leads ok mask B js C h) : Leads ok mask A (is ++ js) C (g ||| h) := by
  unfold Leads at *
  rw [frames_append, h1]
  show nes.frames ok mask frameFuel js B g = _
  rw [frames_acc, h2]; rfl

/-- a chain of segments -/
theorem chain (inp : Nat → List UInt8) (st : Nat → Machine) (a : Nat) : ∀ n,
    (∀ i, a ≤ i → i < a + n → ∃ h, Leads ok mask (st i) (inp i) (st (i + 1)) h) →
    ∃ h, Leads ok mask (st a) ((List.range' a n).flatMap inp) (st (a + n)) h ∧
      ∀ i g, a ≤ i → i < a + n → Leads ok mask (st i) (inp i) (st (i + 1)) g → ∀ b, g.testBit b = true → h.testBit b = true := by
  intro n
  induction n with
  | zero => intro _; exact ⟨0, rfl, fun i g h1 h2 => absurd h2 (by omega)⟩
  | succ n ih =>
    intro H
    obtain ⟨h, h1, h2⟩ := ih fun i l u => H i l (by omega)
    obtain ⟨g, hg⟩ := H (a + n) (by omega) (by omega)
    refine ⟨h ||| g, ?_, ?_⟩
    · rw [List.range'_concat, List.flatMap_append]
      have := Leads.append ok mask h1 hg
      simpa [Nat.add_assoc] using this
    · intro i g' l u hg' b hb
      rw [Nat.testBit_or, Bool.or_eq_true]
      rcases Nat.lt_or_ge i (a + n) with hi | hi
      · exact .inl (h2 i g' l hi hg' b hb)
      · have : i = a + n := by omega
        subst this
        unfold Leads at hg hg'
        rw [hg] at hg'; cases hg'; exact .inr hb
end

/-! ### What is checked at every step -/

/-- $C0 = 4: the game is in play (its "game mode"); $68 is not 10: the curtain of the end of the game is not falling.
What these bytes mean is an observation about the game, not a theorem. -/
def okPlay (m : Machine) : Bool := m.bus.fault == 0 && m.bus.ram.get! 0xC0 == 4 && m.bus.ram.get! 0x68 != 10
def okAny (m : Machine) : Bool := m.bus.fault == 0
/-- bit 0: $56, the number of rows completed by the last piece, is not 0 -/
def rows (m : Machine) : Nat := if m.bus.ram.get! 0x56 != 0 then 1 else 0

theorem blind_play : Blind okPlay := fun _ _ _ _ _ => rfl
theorem blind_any : Blind okAny := fun _ _ _ _ _ => rfl
theorem blind_rows : Blind rows := fun _ _ _ _ _ => rfl

/-- the parts of `okPlay`, `okAny` and `rows` that look at RAM -/
@[inline] def okPlayR (ram : ByteArray) : Bool := ram.get! 0xC0 == 4 && ram.get! 0x68 != 10
@[inline] def rowsR (ram : ByteArray) : Nat := if ram.get! 0x56 != 0 then 1 else 0
theorem okPlay_ram (m : Machine) : okPlay m = (m.bus.fault == 0 && okPlayR m.bus.ram) := Bool.and_assoc _ _ _
theorem okAny_ram (m : Machine) : okAny m = (m.bus.fault == 0 && (fun _ => true) m.bus.ram) := (Bool.and_true _).symm

/-- The same state with its own copy of the ROM; otherwise the threads fight over one reference count. -/
@[noinline] def own (m : Machine) : Machine := { m with bus := { m.bus with rom := m.bus.rom.extract 0 m.bus.rom.size } }
theorem own_eq (m : Machine) : own m = m := by unfold own; rw [ByteArray.extract_zero_size]

/-- the check of a segment of the prefix -/
def segPre (A : Machine) (is : List UInt8) (B : Machine) : Bool :=
  match Flat.framesQ (fun _ => true) (fun _ => 0) okAny (fun _ => 0) frameFuel is (own A) 0 with
  | some (S, _) => decide (S = B)
  | none => false
/-- the check of a segment of the loop -/
def segLoop (A : Machine) (is : List UInt8) (B : Machine) (needRows : Bool) : Bool :=
  match Flat.framesQ okPlayR rowsR okPlay rows frameFuel is (own A) 0 with
  | some (S, h) => decide (S = B) && (!needRows || h.testBit 0)
  | none => false

theorem segPre_sound {A B : Machine} {is : List UInt8} (h : segPre A is B = true) : ∃ g, Leads okAny (fun _ => 0) A is B g := by
  unfold segPre at h
  rw [own_eq, Flat.framesQ_eq _ _ okAny (fun _ => 0) okAny_ram (fun _ => rfl)] at h
  split at h
  · next S g hs => exact ⟨g, by unfold Leads; rw [hs, of_decide_eq_true h]⟩
  · cases h
theorem segLoop_sound {A B : Machine} {is : List UInt8} {r : Bool} (h : segLoop A is B r = true) :
    ∃ g, Leads okPlay rows A is B g ∧ (r = true → g.testBit 0 = true) := by
  unfold segLoop at h
  rw [own_eq, Flat.framesQ_eq _ _ okPlay rows okPlay_ram (fun _ => rfl)] at h
  split at h
  · next S g hs =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    refine ⟨g, by unfold Leads; rw [hs, of_decide_eq_true h.1], fun hr => ?_⟩
    rcases h.2 with h2 | h2
    · rw [hr] at h2; cases h2
    · exact h2
  · cases h

/-- **Endless play.**  See the head of this file. -/
theorem forever_of_segments (inp : Nat → List UInt8) (st : Nat → Machine) (a b : Nat) (hb : 0 < b) (hne : inp a ≠ [])
    (hpre : ∀ i, i < a → segPre (st i) (inp i) (st (i + 1)) = true)
    (hloop : ∀ i, a ≤ i → i < a + b → segLoop (st i) (inp i) (st (i + 1)) (i == a) = true)
    (hend : st (a + b) = st a) :
    ∃ u : Nat → UInt8, let c := nes.run u (st 0, 0)
      (∀ n, 0 < n → (c n).1.bus.fault = 0) ∧
      (∃ N, ∀ n, N ≤ n → (c n).1.bus.ram.get! 0xC0 = 4 ∧ (c n).1.bus.ram.get! 0x68 ≠ 10) ∧
      (∀ N, ∃ n, N ≤ n ∧ (c n).1.bus.ram.get! 0x56 ≠ 0) ∧
      (∀ F, ∃ n, F ≤ (c n).2) := by
  obtain ⟨g, hg, _⟩ := chain okAny (fun _ => 0) inp st 0 a fun i _ hi => segPre_sound (hpre i (by omega))
  obtain ⟨h, hh, hbits⟩ := chain okPlay rows inp st a b fun i l u => by
    obtain ⟨g, h1, _⟩ := segLoop_sound (hloop i l u); exact ⟨g, h1⟩
  rw [hend] at hh
  have hit : h.testBit 0 = true := by
    obtain ⟨g', h1, h2⟩ := segLoop_sound (hloop a (Nat.le_refl _) (by omega))
    exact hbits a g' (Nat.le_refl _) (by omega) h1 0 (h2 (by simp))
  have ne : (List.range' a b).flatMap inp ≠ [] := by
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [List.range'_succ, List.flatMap_cons]
    intro e; exact hne (List.append_eq_nil_iff.1 e).1
  rw [Nat.zero_add] at hg
  have F := nes.forever okAny okPlay rows frameFuel (st 0) (st a) ((List.range' 0 a).flatMap inp) ((List.range' a b).flatMap inp)
    ne g h hg hh
  obtain ⟨f1, f2, f3, f4⟩ := F
  refine ⟨_, ?_, ?_, ?_, f4⟩
  · intro n hn
    rcases Nat.lt_or_ge ((List.range' 0 a).flatMap inp).length
      (nes.run (script ((List.range' 0 a).flatMap inp) ((List.range' a b).flatMap inp) ne) (st 0, 0) n).2 with q | q
    · have := f2 n q; simp only [okPlay, Bool.and_eq_true, beq_iff_eq] at this; exact this.1.1
    · have := f1 n hn q; simp only [okAny, beq_iff_eq] at this; exact this
  · obtain ⟨N, hN⟩ := f4 (((List.range' 0 a).flatMap inp).length + 1)
    refine ⟨N, fun n hn => ?_⟩
    have := f2 n (Nat.lt_of_lt_of_le hN (nes.count_mono _ _ _ _ hn))
    simp only [okPlay, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at this
    exact ⟨this.1.2, this.2⟩
  · intro N
    obtain ⟨n, h1, _, h3⟩ := f3 0 hit N
    refine ⟨n, h1, fun e => ?_⟩
    unfold rows at h3
    rw [e] at h3; simp at h3
end NES
