/-
  One movie for (almost) every content that the RAM may have when the console is switched on.

  The game looks at five bytes, $750 to $754, to find out whether the console was only reset ("warm start"): if all five
  hold a certain mark it keeps the high scores that are in RAM, otherwise it clears them and writes the mark.
  It compares byte after byte and stops at the first difference.  So there is one case for each place of the first
  difference and each value found there.  All of them are played with all other bytes marked as unknown.  After `n0` pictures
  the value found no longer matters, and only $755 to $7FF are still unknown, bytes that the game never uses.  Each
  further comparison costs a few cycles, so the five places may still differ in the position inside the picture; they
  are played on until they are in the state in which segment `j` of the movie starts.  From there the movie is
  checked once, with $755 to $7FF marked.
-/
import NesLean.Transfer
import NesLean.Pack
set_option linter.unusedSectionVars false
namespace NES
open Replay Tr

/-! ### Checks on the tracked console -/

def okAnyT (t : Tracked) : Bool := !t.bus.hit && known33 t && t.bus.sys.fault == 0
def okPlayT (t : Tracked) : Bool :=
  !t.bus.hit && known33 t && t.bus.sys.fault == 0 && okPlayR t.bus.sys.ram &&
    t.bus.un.get! 0xC0 == 0 && t.bus.un.get! 0x68 == 0 && t.bus.un.get! 0x56 == 0

theorem sees_any : Sees okAny (fun _ => 0) okAnyT := by
  intro t h
  simp only [okAnyT, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  refine ⟨h.1.1, h.1.2, fun u m l => ⟨?_, rfl⟩⟩
  obtain ⟨r, rfl, _⟩ := like_iff.1 l
  exact beq_iff_eq.2 h.2

theorem sees_play : Sees okPlay rows okPlayT := by
  intro t h
  simp only [okPlayT, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨h1, h2, fun u m l => ?_⟩
  obtain ⟨r, rfl, ha⟩ := like_iff.1 l
  constructor
  · rw [okPlay_ram]
    show (t.bus.sys.fault == 0 && okPlayR r) = true
    unfold okPlayR at h4 ⊢
    rw [ha.2 _ h5, ha.2 _ h6, h4, h3]; rfl
  · show rowsR r = rowsR t.bus.sys.ram
    unfold rowsR; rw [ha.2 _ h7]

/-- a console state with marks -/
def withMarks (m : Machine) (un : ByteArray) : Tracked :=
  { a := m.a, x := m.x, y := m.y, s := m.s, p := m.p, early := m.early, pc := m.pc, bus := { sys := m.bus, un := un, hit := false } }

theorem like_marks {u : ByteArray} {m : Machine} {t : Tracked} {B : Machine} {un : ByteArray} (h : Like u m t) (h1 : mach t = B) (h2 : t.bus.un = un) :
    Like u m (withMarks B un) := by
  subst h1 h2
  obtain ⟨r, rfl, ha⟩ := like_iff.1 h
  exact ⟨⟨r, rfl, ha⟩, rfl⟩

def segT (mask : Machine → Nat) (okT : Tracked → Bool) (un un' : ByteArray) (A : Machine) (is : List UInt8) (B : Machine) (need : Bool) : Bool :=
  match framesT mask okT frameFuel is (withMarks (own A) un) 0 with
  | some (t, h) => decide (mach t = B) && decide (t.bus.un = un') && (!need || h.testBit 0)
  | none => false

/-- all consoles that `A` stands for are led to consoles that `B` stands for, with the same bits of `mask` -/
def LeadsT (ok : Machine → Bool) (mask : Machine → Nat) (un un' : ByteArray) (A : Machine) (is : List UInt8) (B : Machine) (g : Nat) : Prop :=
  ∀ u m, Like u m (withMarks A un) → ∃ m', Leads ok mask m is m' g ∧ Like u m' (withMarks B un')

theorem segT_sound {ok : Machine → Bool} {mask : Machine → Nat} {okT : Tracked → Bool} (S : Sees ok mask okT) (hok : Blind ok) (hm : Blind mask)
    {un un' : ByteArray} {A B : Machine} {is : List UInt8} {need : Bool} (h : segT mask okT un un' A is B need = true) :
    ∃ g, LeadsT ok mask un un' A is B g ∧ (need = true → g.testBit 0 = true) := by
  unfold segT at h
  rw [own_eq] at h
  split at h
  case h_2 => cases h
  next t g e =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨g, fun u m l => ?_, fun hn => ?_⟩
  · obtain ⟨m', e1, l1⟩ := framesT_sound ok mask okT S frameFuel is _ m 0 _ l e
    refine ⟨m', ?_, like_marks l1 h1 h2⟩
    unfold Leads; rw [← framesF_eq ok mask hok hm]; exact e1
  · rcases h3 with h3 | h3
    · rw [hn] at h3; cases h3
    · exact h3

theorem LeadsT.append {ok : Machine → Bool} {mask : Machine → Nat} {un1 un2 un3 : ByteArray} {A B C : Machine} {is js : List UInt8} {g h : Nat}
    (h1 : LeadsT ok mask un1 un2 A is B g) (h2 : LeadsT ok mask un2 un3 B js C h) : LeadsT ok mask un1 un3 A (is ++ js) C (g ||| h) := by
  intro u m l
  obtain ⟨m1, a1, l1⟩ := h1 u m l
  obtain ⟨m2, a2, l2⟩ := h2 u m1 l1
  exact ⟨m2, Leads.append ok mask a1 a2, l2⟩

theorem chainT {ok : Machine → Bool} {mask : Machine → Nat} {un : ByteArray} (inp : Nat → List UInt8) (st : Nat → Machine) (a : Nat) : ∀ n,
    (∀ i, a ≤ i → i < a + n → ∃ h, LeadsT ok mask un un (st i) (inp i) (st (i + 1)) h) →
    ∃ h, LeadsT ok mask un un (st a) ((List.range' a n).flatMap inp) (st (a + n)) h := by
  intro n
  induction n with
  | zero => intro _; exact ⟨0, fun u m l => ⟨m, rfl, l⟩⟩
  | succ n ih =>
    intro H
    obtain ⟨h, h1⟩ := ih fun i l u => H i l (by omega)
    obtain ⟨g, hg⟩ := H (a + n) (by omega) (by omega)
    refine ⟨h ||| g, ?_⟩
    rw [List.range'_concat, List.flatMap_append]
    have := h1.append hg
    simpa [Nat.add_assoc] using this

/-! ### Endless play with a given movie -/

/-- what is said of a run; the same four points as in `Data.forever` -/
def Good (c : Nat → Machine × Nat) : Prop :=
  (∀ n, 0 < n → (c n).1.bus.fault = 0) ∧
  (∃ N, ∀ n, N ≤ n → (c n).1.bus.ram.get! 0xC0 = 4 ∧ (c n).1.bus.ram.get! 0x68 ≠ 10) ∧
  (∀ N, ∃ n, N ≤ n ∧ (c n).1.bus.ram.get! 0x56 ≠ 0) ∧
  (∀ F, ∃ n, F ≤ (c n).2)

theorem good_of_leads {T S : Machine} {pre loop : List UInt8} {g h : Nat} (ne : loop ≠ [])
    (hg : Leads okAny (fun _ => 0) T pre S g) (hh : Leads okPlay rows S loop S h) (hit : h.testBit 0 = true) :
    Good (nes.run (script pre loop ne) (T, 0)) := by
  obtain ⟨f1, f2, f3, f4⟩ := nes.forever okAny okPlay rows frameFuel T S pre loop ne g h hg hh
  refine ⟨?_, ?_, ?_, f4⟩
  · intro n hn
    rcases Nat.lt_or_ge pre.length (nes.run (script pre loop ne) (T, 0) n).2 with q | q
    · have := f2 n q; simp only [okPlay, Bool.and_eq_true, beq_iff_eq] at this; exact this.1.1
    · have := f1 n hn q; simp only [okAny, beq_iff_eq] at this; exact this
  · obtain ⟨N, hN⟩ := f4 (pre.length + 1)
    refine ⟨N, fun n hn => ?_⟩
    have := f2 n (Nat.lt_of_lt_of_le hN (nes.count_mono _ _ _ _ hn))
    simp only [okPlay, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at this
    exact ⟨this.1.2, this.2⟩
  · intro N
    obtain ⟨n, h1, _, h3⟩ := f3 0 hit N
    refine ⟨n, h1, fun e => ?_⟩
    unfold rows at h3
    rw [e] at h3; simp at h3

/-- One movie for all consoles that the start stands for: the unknown bytes are the same at both ends of the loop. -/
theorem good_of_tracked {un : ByteArray} {S : Machine} {pre loop : List UInt8} {h : Nat} (ne : loop ≠ [])
    (hh : LeadsT okPlay rows un un S loop S h) (hit : h.testBit 0 = true) (T : Machine) (u : ByteArray)
    (hg : ∃ m g, Leads okAny (fun _ => 0) T pre m g ∧ Like u m (withMarks S un)) :
    Good (nes.run (script pre loop ne) (T, 0)) := by
  obtain ⟨m, g, h1, l⟩ := hg
  obtain ⟨m', h2, l'⟩ := hh u m l
  have e : m' = m := by
    obtain ⟨r, rfl, ha⟩ := like_iff.1 l
    obtain ⟨r', rfl, ha'⟩ := like_iff.1 l'
    rw [ha.unique ha']
  rw [e] at h2
  exact good_of_leads ne h1 h2 hit

/-! ### Power-on with unknown RAM -/

/-- 2048 bytes given by a function -/
def tab (f : Nat → UInt8) : ByteArray := ⟨Array.ofFn (n := 2048) fun i => f i.val⟩
theorem tab_size (f : Nat → UInt8) : (tab f).size = 2048 := Array.size_ofFn
theorem tab_get (f : Nat → UInt8) (i : Nat) : (tab f).get! i = if i < 2048 then f i else 0 := by
  rw [ba_get]; unfold tab
  by_cases h : i < 2048
  · rw [ite_eq_left h, Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; exact h), Array.getElem_ofFn]; rfl
  · rw [ite_eq_right h, Array.getElem?_eq_none (by rw [Array.size_ofFn]; omega)]; rfl

/-- the mark of a warm start, in $750 to $754 -/
def warm : Nat → UInt8
  | 0 => 0x12 | 1 => 0x34 | 2 => 0x56 | 3 => 0x78 | _ => 0x9A

/-- only $755 to $7FF are unknown -/
def junk : ByteArray := tab fun j => if j < 0x755 then 0 else 1
/-- the first difference from the mark is at $750 + i, the byte there is `v`; nothing else is known -/
def caseUn (i : Nat) : ByteArray := tab fun j => if 0x750 ≤ j ∧ j ≤ 0x750 + i then 0 else 1
def caseRam (i : Nat) (v : UInt8) : ByteArray := tab fun j => if 0x750 ≤ j ∧ j < 0x750 + i then warm (j - 0x750) else if j = 0x750 + i then v else 0

theorem powerOn_ram (rom r r' : ByteArray) (rule align par vbl : UInt8) :
    Machine.powerOn rom r rule align par vbl = wr (Machine.powerOn rom r' rule align par vbl) r ∧
      (Machine.powerOn rom r' rule align par vbl).bus.ram = r' := by
  constructor
  · unfold Machine.powerOn wr Sys.withRam
    dsimp only
    congr 1
  · unfold Machine.powerOn; rfl

theorem case_like (rom r : ByteArray) (rule align par vbl : UInt8) (hr : r.size = 2048) (i : Nat)
    (hw : ∀ k, k < i → r.get! (0x750 + k) = warm k) :
    Like r (Machine.powerOn rom r rule align par vbl) (withMarks (Machine.powerOn rom (caseRam i (r.get! (0x750 + i))) rule align par vbl) (caseUn i)) := by
  obtain ⟨e1, e2⟩ := powerOn_ram rom r (caseRam i (r.get! (0x750 + i))) rule align par vbl
  generalize Machine.powerOn rom (caseRam i (r.get! (0x750 + i))) rule align par vbl = P at e1 e2 ⊢
  rw [e1]
  refine like_iff.2 ⟨r, rfl, ?_⟩
  show Agree r (caseUn i) r P.bus.ram
  rw [e2]
  refine ⟨by rw [hr]; exact (tab_size _).symm, fun j hj => ?_, fun _ _ => rfl⟩
  unfold caseUn at hj; unfold caseRam
  rw [tab_get] at hj ⊢
  by_cases h : j < 2048
  · rw [ite_eq_left h] at hj ⊢
    by_cases h2 : 0x750 ≤ j ∧ j ≤ 0x750 + i
    · by_cases h3 : j = 0x750 + i
      · rw [ite_eq_right (by omega), ite_eq_left h3, h3]
      · rw [ite_eq_left (by omega)]
        have := hw (j - 0x750) (by omega)
        rw [show 0x750 + (j - 0x750) = j by omega] at this; exact this
    · rw [ite_eq_right h2] at hj; cases hj
  · rw [ite_eq_right h, ba_get, Array.getElem?_eq_none (by have : r.data.size = 2048 := hr; omega)]; rfl

/-- the first difference -/
theorem first_diff (r : ByteArray) (h : ∃ i, i < 5 ∧ r.get! (0x750 + i) ≠ warm i) :
    ∃ i, i < 5 ∧ r.get! (0x750 + i) ≠ warm i ∧ ∀ k, k < i → r.get! (0x750 + k) = warm k := by
  obtain ⟨i, hi, hn⟩ := h
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases q : ∃ k, k < i ∧ r.get! (0x750 + k) ≠ warm k
    · obtain ⟨k, k1, k2⟩ := q; exact ih k k1 (by omega) k2
    · exact ⟨i, hi, hn, fun k hk => Classical.byContradiction fun hh => q ⟨k, hk, hh⟩⟩

namespace Data
variable (d : Data)

def startCase (i : Nat) (v : UInt8) : Machine := Machine.powerOn d.rom (caseRam i v) d.rule d.align d.par d.vbl
/-- the state after `n0` pictures, if the first difference is at $750 + i -/
def common (n0 i : Nat) : Machine :=
  match framesT (fun _ => 0) okAnyT frameFuel ((d.inp 0).take n0) (withMarks (own (d.startCase i (warm i + 1))) (caseUn i)) 0 with
  | some (t, _) => mach t
  | none => d.start
/-- it does not depend on the value at $750 + i -/
def startsT (n0 i : Nat) : Bool :=
  let C := d.common n0 i
  (List.range 256).all fun v => v.toUInt8 == warm i || segT (fun _ => 0) okAnyT (caseUn i) junk (d.startCase i v.toUInt8) ((d.inp 0).take n0) C false
/-- the input between the first `n0` pictures and segment `j` -/
def between (n0 j : Nat) : List UInt8 := (d.inp 0).drop n0 ++ (List.range' 1 (j - 1)).flatMap d.inp
/-- and it leads to the start of segment `j` -/
def joinT (n0 j i : Nat) : Bool := segT (fun _ => 0) okAnyT junk junk (d.common n0 i) (d.between n0 j) (d.st j) false
/-- the check of segment `i` with marks; those before `j` are not needed -/
def segm (j i : Nat) : Bool :=
  i < j ||
  let is := d.inp i
  !is.isEmpty && if i < d.a then segT (fun _ => 0) okAnyT junk junk (d.st i) is (d.st (i + 1)) false
    else segT rows okPlayT junk junk (d.st i) is (d.st (i + 1)) (i == d.a)
def partm (j p : Nat) : Bool := ((d.range p).map fun i => Task.spawn fun _ => d.segm j i).all Task.get

theorem partm_sound {j p i : Nat} (h : d.partm j p = true) (hk : 0 < d.k) (hi : i < d.a + d.b) (hp : i / d.k = p) : d.segm j i = true := by
  unfold partm at h
  rw [List.all_map, List.all_eq_true] at h
  refine h i ?_
  unfold range
  rw [List.mem_filterMap]
  have e : p * d.k + i % d.k = i := by rw [← hp, Nat.mul_comm]; exact Nat.div_add_mod i d.k
  exact ⟨i % d.k, List.mem_range.2 (Nat.mod_lt _ hk), by rw [e]; exact ite_eq_left hi⟩

/-- **One movie for every RAM.**  In words: there is one input for controller 1 (one byte of buttons per picture, for ever) such that,
whatever the 2048 bytes of RAM hold when the console is switched on, unless $750 to $754 all hold the mark of a warm start, `Good` holds:
nothing happens that the model leaves out, the game is in play from some moment on, rows are completed again and again,
and every picture is reached. -/
theorem forever_any (n0 j : Nat) (hj : 0 < j) (ha : j ≤ d.a) (hb : 0 < d.b) (hk : 0 < d.k) (n : Nat) (hn : d.a + d.b ≤ n * d.k)
    (h0 : ∀ i, i < 5 → d.startsT n0 i = true) (h1 : ∀ i, i < 5 → d.joinT n0 j i = true) (h : ∀ p, p < n → d.partm j p = true) :
    ∃ u : Nat → UInt8, ∀ ram : ByteArray, ram.size = 2048 → (∃ i, i < 5 ∧ ram.get! (0x750 + i) ≠ warm i) →
      Good (nes.run u (Machine.powerOn d.rom ram d.rule d.align d.par d.vbl, 0)) := by
  have all : ∀ i, i < d.a + d.b → d.segm j i = true := fun i hi =>
    d.partm_sound (h (i / d.k) (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega))) hk hi rfl
  -- the loop
  have hend : d.st (d.a + d.b) = d.st d.a := by
    unfold st
    rw [ite_eq_right (by omega), ite_eq_left (Nat.le_refl _), ite_eq_right (by omega), ite_eq_right (by omega)]
  have lp : ∀ i, d.a ≤ i → i < d.a + d.b → ∃ g, LeadsT okPlay rows junk junk (d.st i) (d.inp i) (d.st (i + 1)) g ∧ ((i == d.a) = true → g.testBit 0 = true) := by
    intro i l u
    have := all i u
    unfold segm at this
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, show ¬ i < j by omega, show ¬ i < d.a by omega, false_or, ite_false] at this
    exact segT_sound sees_play blind_play blind_rows this.2
  obtain ⟨g1, l1, b1⟩ := lp d.a (Nat.le_refl _) (by omega)
  obtain ⟨g2, l2⟩ := chainT d.inp d.st (d.a + 1) (d.b - 1) fun i l u => by obtain ⟨g, q, _⟩ := lp i (by omega) (by omega); exact ⟨g, q⟩
  have L := l1.append l2
  rw [show d.a + 1 + (d.b - 1) = d.a + d.b by omega, hend] at L
  have hit : (g1 ||| g2).testBit 0 = true := by rw [Nat.testBit_or, b1 (beq_self_eq_true _)]; rfl
  have ne : d.inp d.a ++ (List.range' (d.a + 1) (d.b - 1)).flatMap d.inp ≠ [] := by
    have := all d.a (by omega)
    unfold segm at this
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, show ¬ d.a < j by omega, false_or, Bool.not_eq_true', List.isEmpty_eq_false_iff] at this
    intro e; exact this.1 (List.append_eq_nil_iff.1 e).1
  -- the prefix from segment `j` on
  obtain ⟨p2, Q⟩ := chainT (ok := okAny) (mask := fun _ => 0) (un := junk) d.inp d.st j (d.a - j) fun i l u => by
    have := all i (by omega)
    unfold segm at this
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, show ¬ i < j by omega, show i < d.a by omega, false_or, ite_true] at this
    obtain ⟨g, q, _⟩ := segT_sound sees_any blind_any (blind_const 0) this.2; exact ⟨g, q⟩
  rw [show j + (d.a - j) = d.a by omega] at Q
  refine ⟨script ((d.inp 0).take n0 ++ (d.between n0 j ++ (List.range' j (d.a - j)).flatMap d.inp)) _ ne, fun ram hr hw => ?_⟩
  obtain ⟨i, i5, hv, hk'⟩ := first_diff ram hw
  have c := h0 i i5
  unfold startsT at c
  have c := List.all_eq_true.1 c (ram.get! (0x750 + i)).toNat (List.mem_range.2 (UInt8.toNat_lt _))
  rw [show (ram.get! (0x750 + i)).toNat.toUInt8 = ram.get! (0x750 + i) from UInt8.ofNat_toNat ..] at c
  simp only [Bool.or_eq_true, beq_iff_eq, hv, false_or] at c
  obtain ⟨g0, s0, _⟩ := segT_sound sees_any blind_any (blind_const 0) c
  have c1 := h1 i i5
  unfold joinT at c1
  obtain ⟨g1, s1, _⟩ := segT_sound sees_any blind_any (blind_const 0) c1
  obtain ⟨m, e1, e2⟩ := (s0.append (s1.append Q)) ram _ (case_like d.rom ram d.rule d.align d.par d.vbl hr i hk')
  exact good_of_tracked ne L hit _ ram ⟨m, _, e1, e2⟩
end Data
end NES
