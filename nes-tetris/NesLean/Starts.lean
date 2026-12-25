/-
  Endless play from every power-on position and (almost) every RAM content.

  When the console is switched on, the picture may stand anywhere, the parity of the processor's cycles may be either, and the blank flag
  may be up or down: 89,342 x 2 x 2 starts.  With no button pressed they fall together quickly, because the game first waits for the picture.
  From each state that is left, a list of buttons ("walk": some visits to the menus) leads into the movie, to its state after `h` pictures.
  From there on one and the same movie is played.  So the buttons depend on the start, but only in the first minutes.

  The check goes in four steps.
  A. Every start, one picture, all RAM marked as unknown.  If no RAM is used, the result must be in the first table.  The few starts in which the
     game is quicker are treated as in step B at once.
  B. Every state of the first table, for each place of the first byte that differs from the mark of a warm start and each value found
     there (NesLean/Fill.lean): after `n` pictures it must be in the second table, with only $755 to $7FF unknown.
  C. Every state of the second table is led by its walk to the state `mid` of the movie.
  D. `mid` is led by the movie to the start of its segment 1.  From there the checks `partm` of Fill.lean go on.
  The tables hold no states, only starts: an entry is the state which that start leads to.
-/
import NesLean.Fill
set_option linter.unusedSectionVars false
set_option maxRecDepth 20000
namespace NES
open Replay Tr

/-! ### Power-on anywhere in the picture -/

/-- Power-on with the picture at `pos` (2 + the last dot that is over, as in `Sys.pos`; all values below 89,342 are possible). -/
def Machine.powerAt (rom ram : ByteArray) (rule : UInt8) (pos : UInt32) (par vbl : UInt8) : Machine :=
  let m := Machine.powerOn rom ram rule 1 par vbl
  { m with bus := { m.bus with pos := pos } }

/-- reading the program does not depend on where the picture is -/
theorem peek_pos (rom ram : ByteArray) (io : Io) (p q : UInt32) (par nmi rule due vague fault : UInt8) (a : UInt16) (h : ¬ a < 0x8000) :
    (Sys.mk rom ram io p par nmi rule due vague fault).peek a = (Sys.mk rom ram io q par nmi rule due vague fault).peek a := by
  have h2 : ¬ a < 0x2000 := fun h' => h (UInt16.lt_trans h' (by decide))
  have h3 : a ≥ 0x8000 := UInt16.not_lt.1 h
  unfold Sys.peek; simp only [h2, h3, ite_false, ite_true]

/-- the earlier definition is a special case -/
theorem Machine.powerOn_at (rom ram : ByteArray) (rule align par vbl : UInt8) :
    Machine.powerOn rom ram rule align par vbl = Machine.powerAt rom ram rule (27 + 1 - align.toUInt32) par vbl := by
  unfold Machine.powerAt Machine.powerOn; dsimp only
  generalize 27 + 1 - align.toUInt32 = q
  generalize 27 + 1 - UInt8.toUInt32 1 = q1
  rw [peek_pos _ _ _ q q1 _ _ _ _ _ _ 0xFFFD (by decide), peek_pos _ _ _ q q1 _ _ _ _ _ _ 0xFFFC (by decide)]

def zeros : ByteArray := tab fun _ => 0
attribute [local irreducible] tab
theorem powerAt_ram (rom r : ByteArray) (rule : UInt8) (pos : UInt32) (par vbl : UInt8) :
    Machine.powerAt rom r rule pos par vbl = wr (Machine.powerAt rom zeros rule pos par vbl) r := by
  unfold Machine.powerAt; rw [(powerOn_ram rom r zeros rule 1 par vbl).1]; rfl

/-! ### Unknown RAM -/

def allUn : ByteArray := tab fun _ => 1

theorem run_sound {A : Machine} {un : ByteArray} {is : List UInt8} {t : Tracked} {g : Nat}
    (e : framesT (fun _ => 0) okAnyT frameFuel is (withMarks (own A) un) 0 = some (t, g)) :
    LeadsT okAny (fun _ => 0) un t.bus.un A is (mach t) g := by
  intro u m l
  rw [own_eq] at e
  obtain ⟨m', e1, l1⟩ := framesT_sound okAny (fun _ => 0) okAnyT sees_any frameFuel is _ m 0 _ l e
  refine ⟨m', ?_, like_marks l1 rfl rfl⟩
  unfold Leads; rw [← framesF_eq okAny (fun _ => 0) blind_any (blind_const 0)]; exact e1

theorem like_all {P : Machine} {r : ByteArray} (hr : r.size = 2048) (hP : P.bus.ram.size = 2048) : Like r (wr P r) (withMarks P allUn) := by
  refine like_iff.2 ⟨r, rfl, by rw [hr]; exact hP.symm, fun j hj => ?_, fun _ _ => rfl⟩
  have hj : allUn.get! j = 0 := hj
  unfold allUn at hj
  rw [tab_get] at hj
  by_cases h : j < 2048
  · rw [ite_eq_left h] at hj; cases hj
  · show r.get! j = P.bus.ram.get! j
    rw [ba_get, ba_get, Array.getElem?_eq_none (by have : r.data.size = 2048 := hr; omega),
      Array.getElem?_eq_none (by have : P.bus.ram.data.size = 2048 := hP; omega)]

theorem of_like_all {P m : Machine} {r : ByteArray} (hr : r.size = 2048) (hP : P.bus.ram.size = 2048) (l : Like r m (withMarks P allUn)) :
    m = wr P r := by
  obtain ⟨q, rfl, ha⟩ := like_iff.1 l
  have hq : q.size = 2048 := (show q.size = P.bus.ram.size from ha.1).trans hP
  have e : q = r := by
    apply ba_ext _ _ (hq.trans hr.symm)
    intro j
    by_cases hj : j < 2048
    · refine ha.3 j ?_
      show allUn.get! j ≠ 0
      unfold allUn; rw [tab_get, ite_eq_left hj]; decide
    · rw [ba_get, ba_get, Array.getElem?_eq_none (by have : q.data.size = 2048 := hq; omega),
        Array.getElem?_eq_none (by have : r.data.size = 2048 := hr; omega)]
  rw [e]; rfl

/-- the first difference from the mark is at $750 + i -/
theorem like_case {P : Machine} {r : ByteArray} (hr : r.size = 2048) (i : Nat) (hw : ∀ k, k < i → r.get! (0x750 + k) = warm k) :
    Like r (wr P r) (withMarks (wr P (caseRam i (r.get! (0x750 + i)))) (caseUn i)) := by
  refine like_iff.2 ⟨r, rfl, ?_⟩
  show Agree r (caseUn i) r (caseRam i (r.get! (0x750 + i)))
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

/-! ### The tables and the checks -/

/-- equality, with the parts that differ most often looked at first -/
def same (p q : Machine) : Bool := p.bus.pos == q.bus.pos && p.pc == q.pc && p.bus.par == q.bus.par && p.bus.io.odd == q.bus.io.odd && decide (p = q)
theorem same_eq {p q : Machine} (h : same p q = true) : p = q := by
  unfold same at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2

/-- the result of `n` pictures without a button, if the marks are then `un'` -/
def idle (n : Nat) (un un' : ByteArray) (A : Machine) : Option Machine :=
  match framesT (fun _ => 0) okAnyT frameFuel (List.replicate n 0) (withMarks (own A) un) 0 with
  | some (t, _) => if t.bus.un = un' then some (mach t) else none
  | none => none
theorem idle_sound {n : Nat} {un un' : ByteArray} {A B : Machine} (h : idle n un un' A = some B) :
    ∃ g, LeadsT okAny (fun _ => 0) un un' A (List.replicate n 0) B g := by
  unfold idle at h
  split at h
  case h_2 => cases h
  next t g e =>
  split at h
  case isFalse => cases h
  next hu => cases h; rw [← hu]; exact ⟨g, run_sound e⟩

def find (T : Array Machine) (r : Option Machine) : Bool :=
  match r with
  | some m => T.any fun q => same m q
  | none => false
theorem find_sound {T : Array Machine} {r : Option Machine} (h : find T r = true) : ∃ m, r = some m ∧ ∃ i, ∃ _ : i < T.size, T[i] = m := by
  unfold find at h
  split at h
  case h_2 => cases h
  next m =>
  obtain ⟨i, hi, e⟩ := Array.any_eq_true.1 h
  exact ⟨m, rfl, i, hi, (same_eq e).symm⟩

/-- step B: all places and values of the first byte that differs from the mark -/
def allRam (n : Nat) (T : Array Machine) (P : Machine) : Bool :=
  (List.range 5).all fun i => (List.range 256).all fun v =>
    v.toUInt8 == warm i || find T (idle n (caseUn i) junk (wr P (caseRam i v.toUInt8)))

theorem allRam_sound {n : Nat} {T : Array Machine} {P : Machine} (h : allRam n T P = true) {r : ByteArray} (hr : r.size = 2048)
    (hw : ∃ i, i < 5 ∧ r.get! (0x750 + i) ≠ warm i) :
    ∃ i, ∃ _ : i < T.size, ∃ m g, Leads okAny (fun _ => 0) (wr P r) (List.replicate n 0) m g ∧ Like r m (withMarks T[i] junk) := by
  obtain ⟨i, i5, hv, hk⟩ := first_diff r hw
  unfold allRam at h
  have c := List.all_eq_true.1 (List.all_eq_true.1 h i (List.mem_range.2 i5)) (r.get! (0x750 + i)).toNat (List.mem_range.2 (UInt8.toNat_lt _))
  rw [show (r.get! (0x750 + i)).toNat.toUInt8 = r.get! (0x750 + i) from UInt8.ofNat_toNat ..] at c
  simp only [Bool.or_eq_true, beq_iff_eq, hv, false_or] at c
  obtain ⟨B, e, j, hj, eB⟩ := find_sound c
  obtain ⟨g, L⟩ := idle_sound e
  obtain ⟨m, e1, e2⟩ := L r _ (like_case hr i hk)
  exact ⟨j, hj, m, g, e1, by rw [eB]; exact e2⟩

/-- step A for one start -/
def startOK (n : Nat) (T1 T2 : Array Machine) (P : Machine) : Bool :=
  P.bus.ram.size == 2048 && (find T1 (idle 1 allUn allUn P) || allRam (n + 1) T2 P)

theorem startOK_sound {n : Nat} {T1 T2 : Array Machine} {P : Machine} (h : startOK n T1 T2 P = true)
    (h1 : ∀ i, ∀ _ : i < T1.size, (T1[i].bus.ram.size == 2048 && allRam n T2 T1[i]) = true) {r : ByteArray} (hr : r.size = 2048)
    (hw : ∃ i, i < 5 ∧ r.get! (0x750 + i) ≠ warm i) :
    ∃ i, ∃ _ : i < T2.size, ∃ is m g, Leads okAny (fun _ => 0) (wr P r) is m g ∧ Like r m (withMarks T2[i] junk) := by
  unfold startOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
  rcases h.2 with q | q
  · obtain ⟨B, e, j, hj, eB⟩ := find_sound q
    obtain ⟨g, L⟩ := idle_sound e
    obtain ⟨m, e1, e2⟩ := L r _ (like_all hr h.1)
    have c := h1 j hj
    simp only [Bool.and_eq_true, beq_iff_eq] at c
    rw [← eB] at e2
    have em := of_like_all hr c.1 e2
    obtain ⟨i, hi, m2, g2, e3, e4⟩ := allRam_sound c.2 hr hw
    rw [em] at e1
    exact ⟨i, hi, _, m2, _, Leads.append okAny (fun _ => 0) e1 e3, e4⟩
  · obtain ⟨i, hi, m2, g2, e3, e4⟩ := allRam_sound q hr hw
    exact ⟨i, hi, _, m2, g2, e3, e4⟩

/-- check `f 0` to `f (w - 1)`, each in a task of its own -/
def spawnAll (w : Nat) (f : Nat → Bool) : Bool := ((List.range w).map fun k => Task.spawn fun _ => f k).all Task.get
theorem spawnAll_sound {w : Nat} {f : Nat → Bool} (h : spawnAll w f = true) {k : Nat} (hk : k < w) : f k = true := by
  unfold spawnAll at h
  rw [List.all_map, List.all_eq_true] at h
  exact h k (List.mem_range.2 hk)

namespace Data
variable (d : Data)

/-- the start with number `s` = 4 x position + 2 x parity + flag -/
def at0 (s : Nat) : Machine := Machine.powerAt d.rom zeros d.rule (s / 4).toUInt32 (s / 2 % 2).toUInt8 (s % 2).toUInt8
def nStarts : Nat := 89342 * 4

/-- first table: one start for each entry -/
def tab1 (R : Array Nat) : Array Machine := R.map fun s => (idle 1 allUn allUn (d.at0 s)).getD d.start
/-- second table: (start, place of the first difference), the value found there is 1 more than in the mark -/
def tab2 (n : Nat) (R : Array (Nat × Nat)) : Array Machine :=
  R.map fun (s, i) => (idle (n + 1) (caseUn i) junk (wr (d.at0 s) (caseRam i (warm i + 1)))).getD d.start
/-- the state of the movie after `h` pictures -/
def mid (h : Nat) : Machine :=
  match framesT (fun _ => 0) okAnyT frameFuel ((d.inp 0).take h) (withMarks (own d.start) (caseUn 0)) 0 with
  | some (t, _) => mach t
  | none => d.start

/-- the starts `lo` to `lo + w` -/
def checkA (n : Nat) (R1 : Array Nat) (R2 : Array (Nat × Nat)) (w p : Nat) : Bool :=
  let T1 := d.tab1 R1; let T2 := d.tab2 n R2
  spawnAll w fun k => startOK n T1 T2 (d.at0 (p * w + k))
def checkB (n : Nat) (R1 : Array Nat) (R2 : Array (Nat × Nat)) (w p : Nat) : Bool :=
  let T1 := d.tab1 R1; let T2 := d.tab2 n R2
  spawnAll w fun k => if h : p * w + k < T1.size then T1[p * w + k].bus.ram.size == 2048 && allRam n T2 T1[p * w + k] else true
def checkC (n h : Nat) (R2 : Array (Nat × Nat)) (walk : Nat → List UInt8) (w p : Nat) : Bool :=
  let T2 := d.tab2 n R2; let M := d.mid h
  spawnAll w fun k => if q : p * w + k < T2.size then segT (fun _ => 0) okAnyT junk junk T2[p * w + k] (walk (p * w + k)) M false else true
def checkD (h : Nat) : Bool := segT (fun _ => 0) okAnyT junk junk (d.mid h) ((d.inp 0).drop h) (d.st 1) false

theorem split_index {w i N : Nat} (hw : 0 < w) (hN : i < N * w) : i / w < N ∧ i % w < w ∧ i / w * w + i % w = i :=
  ⟨Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hN), Nat.mod_lt _ hw, by rw [Nat.mul_comm]; exact Nat.div_add_mod i w⟩

/-- the movie goes on for ever from the start of its segment 1, whatever the unused bytes hold -/
theorem go_on (ha : 1 ≤ d.a) (hb : 0 < d.b) (hk : 0 < d.k) (n : Nat) (hn : d.a + d.b ≤ n * d.k) (h : ∀ p, p < n → d.partm 1 p = true)
    {T : Machine} {u : ByteArray} (hT : ∃ is m g, Leads okAny (fun _ => 0) T is m g ∧ Like u m (withMarks (d.st 1) junk)) :
    ∃ w : Nat → UInt8, Good (nes.run w (T, 0)) := by
  have all : ∀ i, i < d.a + d.b → d.segm 1 i = true := fun i hi =>
    d.partm_sound (h (i / d.k) (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega))) hk hi rfl
  have hend : d.st (d.a + d.b) = d.st d.a := by
    unfold st
    rw [ite_eq_right (by omega), ite_eq_left (Nat.le_refl _), ite_eq_right (by omega), ite_eq_right (by omega)]
  have lp : ∀ i, d.a ≤ i → i < d.a + d.b → ∃ g, LeadsT okPlay rows junk junk (d.st i) (d.inp i) (d.st (i + 1)) g ∧ ((i == d.a) = true → g.testBit 0 = true) := by
    intro i l u
    have := all i u
    unfold segm at this
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, show ¬ i < 1 by omega, show ¬ i < d.a by omega, false_or, ite_false] at this
    exact segT_sound sees_play blind_play blind_rows this.2
  obtain ⟨g1, l1, b1⟩ := lp d.a (Nat.le_refl _) (by omega)
  obtain ⟨g2, l2⟩ := chainT d.inp d.st (d.a + 1) (d.b - 1) fun i l u => by obtain ⟨g, q, _⟩ := lp i (by omega) (by omega); exact ⟨g, q⟩
  have L := l1.append l2
  rw [show d.a + 1 + (d.b - 1) = d.a + d.b by omega, hend] at L
  have hit : (g1 ||| g2).testBit 0 = true := by rw [Nat.testBit_or, b1 (beq_self_eq_true _)]; rfl
  have ne : d.inp d.a ++ (List.range' (d.a + 1) (d.b - 1)).flatMap d.inp ≠ [] := by
    have := all d.a (by omega)
    unfold segm at this
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, show ¬ d.a < 1 by omega, false_or, Bool.not_eq_true', List.isEmpty_eq_false_iff] at this
    intro e; exact this.1 (List.append_eq_nil_iff.1 e).1
  obtain ⟨p2, Q⟩ := chainT (ok := okAny) (mask := fun _ => 0) (un := junk) d.inp d.st 1 (d.a - 1) fun i l u => by
    have := all i (by omega)
    unfold segm at this
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, show ¬ i < 1 by omega, show i < d.a by omega, false_or, ite_true] at this
    obtain ⟨g, q, _⟩ := segT_sound sees_any blind_any (blind_const 0) this.2; exact ⟨g, q⟩
  rw [show 1 + (d.a - 1) = d.a by omega] at Q
  obtain ⟨is, m, g, e1, e2⟩ := hT
  obtain ⟨m', e3, e4⟩ := Q u m e2
  exact ⟨_, good_of_tracked ne L hit T u ⟨m', _, Leads.append okAny (fun _ => 0) e1 e3, e4⟩⟩

/-- **Every start.**  In words: put the picture anywhere at power-on (`pos`, 89,342 places), take either parity and either value of the
blank flag, and any 2048 bytes of RAM, unless $750 to $754 all hold the mark of a warm start.  Then there is an input for controller 1 (one byte of
buttons per picture, for ever) for which `Good` holds: nothing happens that the model leaves out, the game is in play from some
moment on, rows are completed again and again, and every picture is reached.  The input depends on the start. -/
theorem forever_all (ha : 1 ≤ d.a) (hb : 0 < d.b) (hk : 0 < d.k) (n : Nat) (hn : d.a + d.b ≤ n * d.k) (h : ∀ p, p < n → d.partm 1 p = true)
    (n0 h0 : Nat) (R1 : Array Nat) (R2 : Array (Nat × Nat)) (walk : Nat → List UInt8) (wA wB wC NA NB NC : Nat)
    (hA : nStarts ≤ NA * wA) (hB : R1.size ≤ NB * wB) (hC : R2.size ≤ NC * wC) (pA : 0 < wA) (pB : 0 < wB) (pC : 0 < wC)
    (cA : ∀ p, p < NA → d.checkA n0 R1 R2 wA p = true) (cB : ∀ p, p < NB → d.checkB n0 R1 R2 wB p = true)
    (cC : ∀ p, p < NC → d.checkC n0 h0 R2 walk wC p = true) (cD : d.checkD h0 = true) :
    ∀ ram : ByteArray, ram.size = 2048 → (∃ i, i < 5 ∧ ram.get! (0x750 + i) ≠ warm i) →
      ∀ pos par vbl : Nat, pos < 89342 → par < 2 → vbl < 2 →
        ∃ u : Nat → UInt8, Good (nes.run u (Machine.powerAt d.rom ram d.rule pos.toUInt32 par.toUInt8 vbl.toUInt8, 0)) := by
  intro ram hr hw pos par vbl h1 h2 h3
  refine d.go_on ha hb hk n hn h (u := ram) ?_
  have hs : pos * 4 + par * 2 + vbl < nStarts := by unfold nStarts; omega
  have e0 : Machine.powerAt d.rom ram d.rule pos.toUInt32 par.toUInt8 vbl.toUInt8 = wr (d.at0 (pos * 4 + par * 2 + vbl)) ram := by
    rw [powerAt_ram]; unfold at0
    rw [show (pos * 4 + par * 2 + vbl) / 4 = pos by omega, show (pos * 4 + par * 2 + vbl) / 2 % 2 = par by omega, show (pos * 4 + par * 2 + vbl) % 2 = vbl by omega]
  rw [e0]
  generalize pos * 4 + par * 2 + vbl = s at hs
  obtain ⟨a1, a2, a3⟩ := split_index pA (Nat.lt_of_lt_of_le hs hA)
  have c := cA _ a1
  unfold checkA at c
  have c := spawnAll_sound c a2
  rw [a3] at c
  obtain ⟨i, hi, is, m, g, e1, e2⟩ := startOK_sound c (fun j hj => by
    have hj' : j < R1.size := by simpa [tab1] using hj
    obtain ⟨b1, b2, b3⟩ := split_index pB (Nat.lt_of_lt_of_le hj' hB)
    have c := cB _ b1
    unfold checkB at c
    have c := spawnAll_sound c b2
    simp only [b3] at c
    rw [dite_eq_left hj] at c; exact c) hr hw
  have hi' : i < R2.size := by simpa [tab2] using hi
  obtain ⟨b1, b2, b3⟩ := split_index pC (Nat.lt_of_lt_of_le hi' hC)
  have c := cC _ b1
  unfold checkC at c
  have c := spawnAll_sound c b2
  simp only [b3] at c
  rw [dite_eq_left hi] at c
  obtain ⟨g1, s1, _⟩ := segT_sound sees_any blind_any (blind_const 0) c
  unfold checkD at cD
  obtain ⟨g2, s2, _⟩ := segT_sound sees_any blind_any (blind_const 0) cD
  obtain ⟨m', e3, e4⟩ := (s1.append s2) ram m e2
  exact ⟨_, m', _, Leads.append okAny (fun _ => 0) e1 e3, e4⟩
end Data
end NES
