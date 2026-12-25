/-
  A console with a mark on every RAM byte whose content is not known.

  One run of this machine stands for the runs of all consoles that agree on the unmarked bytes: if no
  marked byte is ever used, they all do the same.  The machine of NesLean/Machine.lean is not changed for this.
  (The idea is the one of the sister project tetris-any; the byte-array lemmas are taken from there.)
-/
import NesLean.Sim
import NesLean.Machine
set_option linter.unusedSectionVars false
namespace NES

/-! ### Byte arrays -/

theorem ba_get (x : ByteArray) (i : Nat) : x.get! i = x.data[i]?.getD 0 := by
  cases x with | mk d => simp [ByteArray.get!, getElem!_def]; cases d[i]? <;> rfl
theorem ba_set_size (x : ByteArray) (i : Nat) (v : UInt8) : (x.set! i v).size = x.size := by
  cases x with | mk d => simp [ByteArray.set!, ByteArray.size]
theorem ba_get_set (x : ByteArray) (i j : Nat) (v : UInt8) :
    (x.set! i v).get! j = if i = j ∧ i < x.size then v else x.get! j := by
  rw [ba_get, ba_get]
  cases x with | mk d =>
  simp only [ByteArray.set!, ByteArray.size, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases h : i = j
  · subst h
    by_cases h2 : i < d.size
    · simp [h2]
    · simp [h2]
  · simp [h]
theorem ba_ext (x y : ByteArray) (h1 : x.size = y.size) (h2 : ∀ i, x.get! i = y.get! i) : x = y := by
  apply ByteArray.ext
  apply Array.ext h1
  intro i hi hj
  have := h2 i
  rw [ba_get, ba_get] at this
  rw [Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hj] at this
  exact this
theorem ba_extract (x : ByteArray) (a b i : Nat) : (x.extract a b).get! i = if i < min b x.size - a then x.get! (a + i) else 0 := by
  rw [ba_get, ba_get, ByteArray.data_extract, Array.getElem?_extract]
  by_cases h : i < min b x.size - a
  · rw [ite_eq_left h]; exact congrArg (Option.getD · 0) (ite_eq_left h)
  · rw [ite_eq_right h]; exact congrArg (Option.getD · 0) (ite_eq_right h)

/-- `x` is the known `y` wherever `un` is 0, and the unknown `u` elsewhere -/
structure Agree (u un x y : ByteArray) : Prop where
  size : x.size = y.size
  known : ∀ i, un.get! i = 0 → x.get! i = y.get! i
  unknown : ∀ i, un.get! i ≠ 0 → x.get! i = u.get! i

theorem Agree.set {u un x y : ByteArray} (h : Agree u un x y) (i : Nat) (v : UInt8) :
    Agree u (un.set! i 0) (x.set! i v) (y.set! i v) := by
  refine ⟨by rw [ba_set_size, ba_set_size]; exact h.1, fun j hj => ?_, fun j hj => ?_⟩
  · rw [ba_get_set, ba_get_set, h.1]
    by_cases hc : i = j ∧ i < y.size
    · obtain ⟨rfl, hc2⟩ := hc; simp [hc2]
    · simp only [hc, ite_false]
      rw [ba_get_set] at hj
      by_cases hi : i = j ∧ i < un.size
      · obtain ⟨rfl, _⟩ := hi
        have hy : ¬ i < y.size := fun hh => hc ⟨rfl, hh⟩
        have hx : ¬ i < x.size := by rw [h.1]; exact hy
        have e1 : x.data[i]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hx)
        have e2 : y.data[i]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hy)
        rw [ba_get, ba_get, e1, e2]
      · simp only [hi, ite_false] at hj
        exact h.2 j hj
  · rw [ba_get_set] at hj
    by_cases hi : i = j ∧ i < un.size
    · rw [ite_eq_left hi] at hj; exact absurd rfl hj
    · rw [ite_eq_right hi] at hj
      have hne : i ≠ j := by
        rintro rfl
        have : un.data[i]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt fun hh => hi ⟨rfl, hh⟩)
        rw [ba_get, this] at hj; exact hj rfl
      rw [ba_get_set, ite_eq_right (fun hh => hne hh.1)]
      exact h.3 j hj

/-- the marks and the unknown bytes determine the RAM -/
theorem Agree.unique {u un x x' y : ByteArray} (h : Agree u un x y) (h' : Agree u un x' y) : x = x' := by
  apply ba_ext _ _ (h.1.trans h'.1.symm)
  intro i
  by_cases e : un.get! i = 0
  · rw [h.2 i e, h'.2 i e]
  · rw [h.3 i e, h'.3 i e]

/-! ### Another RAM in the same console -/

namespace Sys
@[inline] def withRam (s : Sys) (r : ByteArray) : Sys := { s with ram := r }
variable (s : Sys) (r : ByteArray)

theorem event_ram : (s.withRam r).event = s.event.withRam r := by
  unfold event withRam shown
  dsimp only
  repeat' split
  all_goals rfl
theorem tick_ram : (s.withRam r).tick = s.tick.withRam r := by
  unfold tick
  have e := event_ram { s with pos := s.pos + 3, par := s.par ^^^ 1, nmi := if s.nmi == 0 then 0 else if s.nmi < 3 then s.nmi + 1 else 3 } r
  unfold withRam at e ⊢
  dsimp only at e ⊢
  split
  · rfl
  · exact e
theorem ticks_ram (n : Nat) : ∀ s : Sys, ticks n (s.withRam r) = (ticks n s).withRam r := by
  induction n with
  | zero => intro s; rfl
  | succ n ih => intro s; show ticks n (s.withRam r).tick = _; rw [tick_ram, ih]; rfl
theorem raise_ram (f : Fault) : (s.withRam r).raise f = (s.raise f).withRam r := by
  unfold raise withRam; dsimp only; split <;> rfl
theorem ppuWrite_ram (a : UInt16) (d : UInt8) : (s.withRam r).ppuWrite a d = (s.ppuWrite a d).withRam r := by
  unfold ppuWrite vramWrite raise drawing inBlank shown withRam
  dsimp only
  repeat' split
  all_goals rfl
theorem mapperWrite_ram (a : UInt16) (d : UInt8) : (s.withRam r).mapperWrite a d = (s.mapperWrite a d).withRam r := by
  unfold mapperWrite raise withRam
  dsimp only
  repeat' split
  all_goals rfl
theorem mapperWrite_keep (a : UInt16) (d : UInt8) : (s.mapperWrite a d).ram = s.ram := by
  unfold mapperWrite raise
  dsimp only
  repeat' split
  all_goals rfl
theorem ioReadFx_ram (a : UInt16) : (s.withRam r).ioReadFx a = (s.ioReadFx a).withRam r := by
  unfold ioReadFx raise withRam
  dsimp only
  repeat' split
  all_goals rfl
theorem ioPeek_ram (a : UInt16) : (s.withRam r).ioPeek a = s.ioPeek a := rfl
theorem readFx_ram (a : UInt16) : (s.withRam r).readFx a = (s.readFx a).withRam r := by
  unfold readFx; split
  · rfl
  · split
    · rfl
    · exact ioReadFx_ram ..
theorem idleFx_ram (a : UInt16) : (s.withRam r).idleFx a = (s.idleFx a).withRam r := by
  unfold idleFx; split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · exact ioReadFx_ram ..
theorem tick_keep : s.tick.ram = s.ram := by
  unfold tick event; dsimp only
  repeat' split
  all_goals rfl
theorem ticks_keep (n : Nat) : ∀ s : Sys, (ticks n s).ram = s.ram := by
  induction n with
  | zero => intro s; rfl
  | succ n ih => intro s; show (ticks n s.tick).ram = _; rw [ih, tick_keep]
theorem copy_keep (d : UInt8) : (s.spriteCopy d).ram = s.ram := by
  unfold spriteCopy; split
  · unfold raise; split <;> rfl
  · dsimp only; rw [ticks_keep, tick_keep]
theorem ioWrite_keep (a : UInt16) (d : UInt8) : (s.ioWrite a d).ram = s.ram := by
  have c := copy_keep s d
  unfold ioWrite ppuWrite vramWrite raise
  dsimp only
  repeat' split
  all_goals first | rfl | exact c
theorem ioWrite_copy (d : UInt8) : s.ioWrite 0x4014 d = s.spriteCopy d := by
  unfold ioWrite
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]; rfl
theorem ioWrite_ram (a : UInt16) (d : UInt8) (h : a ≠ 0x4014) : (s.withRam r).ioWrite a d = (s.ioWrite a d).withRam r := by
  have h' : (a == 0x4014) = false := beq_false_of_ne h
  unfold ioWrite
  rw [h']
  split
  · exact ppuWrite_ram ..
  · unfold raise withRam
    dsimp only
    repeat' split
    all_goals first | rfl | contradiction
end Sys

/-! ### The tracked bus -/

/-- `un`: 1 for a RAM byte whose content is not known.  `hit`: such a byte has been used. -/
structure Tr where
  sys : Sys
  un  : ByteArray
  hit : Bool

@[inline] def ramIx (a : UInt16) : Nat := (a &&& 0x7FF).toNat
/-- is a byte of page `d` marked? -/
def pageMarked (un : ByteArray) (d : UInt8) : Bool :=
  (List.range 256).any fun i => un.get! ((d &&& 7).toNat * 256 + i) != 0

namespace Tr
@[inline] def readFx (c : Tr) (a : UInt16) : Tr :=
  { c with sys := c.sys.readFx a, hit := c.hit || (a < 0x2000 && c.un.get! (ramIx a) != 0) }
@[inline] def poke (c : Tr) (a : UInt16) (v : UInt8) : Tr :=
  { sys := c.sys.poke a v
    un := if a < 0x2000 then (if c.un.get! (ramIx a) == 0 then c.un else c.un.set! (ramIx a) 0) else c.un
    hit := if a == 0x4014 then c.hit || pageMarked c.un v else c.hit }

instance : Bus Tr where
  tick c := { c with sys := c.sys.tick }
  peek c a := c.sys.peek a
  readFx := readFx
  idleFx c a := { c with sys := c.sys.idleFx a }
  poke := poke
  poke2 c a v := if a ≥ 0x8000 then c else c.poke a v
  stop c v := { c with sys := Bus.stop c.sys v }

def bad (c : Tr) : Prop := c.hit = true

/-- the console `b` is the one that `c` stands for, with `u` in the marked bytes -/
def Rel (u : ByteArray) (b : Sys) (c : Tr) : Prop := ∃ r, b = c.sys.withRam r ∧ Agree u c.un r c.sys.ram

theorem keeps : Keeps bad where
  tick _ h := h
  readFx c a h := by show (_ || _) = true; rw [show c.hit = true from h]; rfl
  idleFx _ _ h := h
  poke c a v h := by
    show (if (a == 0x4014) = true then _ else _) = true
    rw [show c.hit = true from h]; split <;> rfl
  poke2 c a v h := by
    show bad (if a ≥ 0x8000 then c else c.poke a v)
    split
    · exact h
    · show (if (a == 0x4014) = true then _ else _) = true
      rw [show c.hit = true from h]; split <;> rfl
  stop _ _ h := h

theorem un_poke {u : ByteArray} (c : Tr) (i : Nat) (r : ByteArray) (v : UInt8) (h : Agree u c.un r c.sys.ram) :
    Agree u (if c.un.get! i == 0 then c.un else c.un.set! i 0) (r.set! i v) (c.sys.ram.set! i v) := by
  split
  · next e =>
    have h2 := h.set i v
    have e0 : c.un.get! i = 0 := by simpa using e
    refine ⟨h2.1, fun j hj => h2.2 j ?_, fun j hj => h2.3 j ?_⟩
    · rw [ba_get_set]; split
      · rfl
      · exact hj
    · rw [ba_get_set, ite_eq_right]
      · exact hj
      · rintro ⟨rfl, _⟩; exact hj e0
  · exact h.set i v

theorem copy_rel {u : ByteArray} (s : Sys) (un r : ByteArray) (d : UInt8) (h : Agree u un r s.ram) (hp : pageMarked un d = false) :
    (s.withRam r).spriteCopy d = (s.spriteCopy d).withRam r := by
  have e : r.extract ((d &&& 7).toNat * 256) ((d &&& 7).toNat * 256 + 256) =
      s.ram.extract ((d &&& 7).toNat * 256) ((d &&& 7).toNat * 256 + 256) := by
    apply ba_ext
    · rw [ByteArray.size_extract, ByteArray.size_extract, h.1]
    · intro i
      rw [ba_extract, ba_extract, h.1]
      split
      · next hi =>
        apply h.2
        unfold pageMarked at hp
        have := List.any_eq_false.1 hp i (List.mem_range.2 (by omega))
        simpa using this
      · rfl
  unfold Sys.spriteCopy
  split
  · exact Sys.raise_ram ..
  · dsimp only
    rw [show (s.withRam r).ram = r from rfl, e]
    have t : ∀ y : Sys, Sys.ticks (if (y.withRam r).tick.par == 0 then 513 else 512) (y.withRam r).tick =
        (Sys.ticks (if y.tick.par == 0 then 513 else 512) y.tick).withRam r := by
      intro y; rw [Sys.tick_ram]; exact Sys.ticks_ram r _ _
    exact t { s with io := { s.io with oam := _ } }

theorem poke_rel {u : ByteArray} (b : Sys) (c : Tr) (a : UInt16) (v : UInt8) (h : Rel u b c) : Rel u (b.poke a v) (c.poke a v) ∨ bad (c.poke a v) := by
  obtain ⟨r, rfl, ha⟩ := h
  unfold poke Sys.poke
  by_cases h1 : a < 0x2000
  · refine .inl ⟨r.set! (ramIx a) v, ?_, ?_⟩
    · dsimp only; rw [ite_eq_left h1, ite_eq_left h1]; rfl
    · dsimp only; rw [ite_eq_left h1, ite_eq_left h1]; exact un_poke c _ r v ha
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : a ≥ 0x8000
    · rw [ite_eq_left h2, ite_eq_left h2]
      refine .inl ⟨r, Sys.mapperWrite_ram .., ?_⟩
      show Agree u (if a < 0x2000 then _ else c.un) r (c.sys.mapperWrite a v).ram
      rw [ite_eq_right h1]
      rw [Sys.mapperWrite_keep]
      exact ha
    · rw [ite_eq_right h2, ite_eq_right h2]
      by_cases h3 : a = 0x4014
      · subst h3
        by_cases hp : pageMarked c.un v = false
        · refine .inl ⟨r, ?_, ?_⟩
          · dsimp only; rw [Sys.ioWrite_copy, Sys.ioWrite_copy]; exact copy_rel _ _ _ _ ha hp
          · dsimp only; rw [Sys.ioWrite_keep]; exact ha
        · refine .inr ?_
          show (c.hit || pageMarked c.un v) = true
          rw [show pageMarked c.un v = true by simpa using hp, Bool.or_true]
      · refine .inl ⟨r, Sys.ioWrite_ram _ _ _ _ h3, ?_⟩
        dsimp only; rw [ite_eq_right h1, Sys.ioWrite_keep]; exact ha

/-- **What the marks are for**: every bus operation keeps the relation, or a marked byte has been used. -/
theorem sim (u : ByteArray) : Sim (Rel u) bad where
  keeps := keeps
  tick := by
    rintro b c ⟨r, rfl, h⟩
    exact .inl ⟨r, Sys.tick_ram .., by show Agree u c.un r c.sys.tick.ram; rw [Sys.tick_keep]; exact h⟩
  readFx := by
    rintro b c a ⟨r, rfl, h⟩
    have kp : (c.sys.readFx a).ram = c.sys.ram := by
      unfold Sys.readFx Sys.ioReadFx Sys.raise; dsimp only
      repeat' split
      all_goals rfl
    by_cases hm : (decide (a < 0x2000) && c.un.get! (ramIx a) != 0) = true
    · exact .inr (by show (c.hit || _) = true; rw [hm, Bool.or_true])
    · refine .inl ⟨?_, r, Sys.readFx_ram .., by show Agree u c.un r (c.sys.readFx a).ram; rw [kp]; exact h⟩
      show Sys.peek _ a = Sys.peek _ a
      unfold Sys.peek
      split
      · next ha =>
        have : c.un.get! (ramIx a) = 0 := by simpa [ha] using hm
        exact h.2 _ this
      · rfl
  idleFx := by
    rintro b c a ⟨r, rfl, h⟩
    have kp : (c.sys.idleFx a).ram = c.sys.ram := by
      unfold Sys.idleFx Sys.ioReadFx Sys.raise; dsimp only
      repeat' split
      all_goals rfl
    exact .inl ⟨r, Sys.idleFx_ram .., by show Agree u c.un r (c.sys.idleFx a).ram; rw [kp]; exact h⟩
  poke := poke_rel
  poke2 := by
    intro b c a v h
    show Rel u (if a ≥ 0x8000 then b else b.poke a v) (if a ≥ 0x8000 then c else c.poke a v) ∨
      bad (if a ≥ 0x8000 then c else c.poke a v)
    split
    · exact .inl h
    · exact poke_rel b c a v h
  stop := by
    rintro b c v ⟨r, rfl, h⟩
    refine .inl ⟨r, Sys.raise_ram .., ?_⟩
    show Agree u c.un r (c.sys.raise .opcode).ram
    rw [show (c.sys.raise .opcode).ram = c.sys.ram by unfold Sys.raise; split <;> rfl]
    exact h
end Tr
end NES
