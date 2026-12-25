import DK.Graph
/-!
# From one segment to the next, into the interrupt handler and back

Each segment is described relative to the memory `ρ` at its start.  `link_ok` moves a state to the start of the next segment, whose
table may treat cells differently.  `nmi_ok` starts the handler in any closed state of the interrupted code, and `ret_ok` shows that
the last two instructions of the handler restore exactly the registers, flags, stack and program counter that it saved.
-/
namespace DK

theorem blt_f {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  cases hb : Nat.blt a b
  · rfl
  · have := blt_iff.1 hb; omega
theorem beq_f {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h
def E.ghost : E → Bool
  | .k _ => true | .v a => Nat.ble 0x10000 a | .rd _ _ => false | .o1 _ x => x.ghost | .o2 _ x y => x.ghost && y.ghost
  | .o3 _ x y z => x.ghost && (y.ghost && z.ghost)
/-- the value does not refer to the memory, only to saved registers -/
def V.ghost (v : V) : Bool := match v.e with | none => true | some e => e.ghost

/-- memory as it is now, with the ROM and the saved registers -/
def reb (R : Nat) (ρ ram : Nat → Nat) (a : Nat) : Nat :=
  bif Nat.blt a 0x4000 then romb R a else bif Nat.blt a 0x10000 then ram a else ρ a
theorem reb_rom {R ρ ram a} (h : a < 0x4000) : reb R ρ ram a = romb R a := by
  unfold reb; rw [blt_iff.2 h]; rfl
theorem reb_ram {R ρ ram a} (h : 0x4000 ≤ a) (h' : a < 0x10000) : reb R ρ ram a = ram a := by
  unfold reb
  rw [blt_f h, blt_iff.2 h']; rfl
theorem reb_gh {R ρ ram a} (h : 0x10000 ≤ a) : reb R ρ ram a = ρ a := by
  unfold reb
  rw [blt_f (Nat.le_trans (by decide) h), blt_f h]; rfl

theorem E.ghost_ev {ρ ρ' : Nat → Nat} (hg : ∀ a, 0x10000 ≤ a → ρ' a = ρ a) : ∀ {e : E}, e.ghost = true → e.ev ρ' = e.ev ρ := by
  intro e
  induction e with
  | k n => intro _; rfl
  | v a => intro h; exact hg a (Nat.le_of_ble_eq_true h)
  | rd _ _ => intro h; cases h
  | o1 o x ih => intro h; simp only [E.ghost] at h; simp only [E.ev, ih h]
  | o2 o x y ih ih' => intro h; simp only [E.ghost, Bool.and_eq_true] at h; simp only [E.ev, ih h.1, ih' h.2]
  | o3 o x y z ih ih' ih'' => intro h; simp only [E.ghost, Bool.and_eq_true] at h; simp only [E.ev, ih h.1, ih' h.2.1, ih'' h.2.2]
theorem V.ghost_den {ρ ρ' : Nat → Nat} (hg : ∀ a, 0x10000 ≤ a → ρ' a = ρ a) {v : V} {x : Nat} (h : v.ghost = true) (hv : v.den ρ x) :
    v.den ρ' x := by
  refine ⟨hv.1, hv.2.1, hv.2.2.1, fun e he => ?_⟩
  unfold V.ghost at h; rw [he] at h
  rw [E.ghost_ev hg h]; exact hv.2.2.2 e he
theorem V.closed_ghost {v : V} (h : Vclosed v = true) : v.ghost = true := by
  unfold Vclosed at h; unfold V.ghost
  split at h
  · rename_i h'; rw [h']
  · rename_i h'; rw [h']; rfl
  · cases h

/-- all numbers from `a`, `2 ^ k` of them -/
def allT (p : Nat → Bool) : Nat → Nat → Bool
  | 0, a => p a
  | k + 1, a => allT p k a && allT p k (a + 2 ^ k)
theorem allT_ok {p k a i} (h : allT p k a = true) (h1 : a ≤ i) (h2 : i < a + 2 ^ k) : p i = true := by
  induction k generalizing a with
  | zero => have : i = a := by omega
            subst this; exact h
  | succ k ih =>
    simp only [allT, Bool.and_eq_true] at h
    by_cases hc : i < a + 2 ^ k
    · exact ih h.1 h1 hc
    · exact ih h.2 (by omega) (by rw [Nat.pow_succ] at h2; omega)

/-- the entry of a cell in the next table admits every value that it can have now -/
def linkCell (T T' : Nat) (sto sto' : Sto) (a : Nat) : Bool :=
  let g := gl T a; let g' := gl T' a
  match look sto' a with
  | some _ => Nat.ble (g' / 65536) 3
  | none => match look sto a with
    | some v => Nat.ble (g' / 65536) 3 && (Nat.ble (g' % 256) v.lo && Nat.ble v.hi (g' / 256 % 256))
    | none => Nat.beq g g' || (Nat.ble (g / 65536) 3 && (Nat.ble (g' / 65536) 3 && (Nat.ble (g' % 256) (g % 256) && Nat.ble (g / 256 % 256) (g' / 256 % 256))))

theorem extra3 {T a x : Nat} (h : cls T a ≤ 3) : Extra T a x := by
  constructor
  · intro h'; have := choice_ge h'; omega
  · intro h'; omega
theorem baseV_range {ρ : Nat → Nat} {a x c l h' : Nat} (h : (baseV a c l h').den ρ x) (hc : choiceC c = false) : l ≤ x ∧ x ≤ h' := by
  unfold baseV at h
  rw [hc] at h
  cases h4 : Nat.ble 4 c
  · rw [h4] at h
    simp only [cond, V.mk'] at h
    cases hb : Nat.beq l h'
    · simp only [hb] at h; exact ⟨h.1, h.2.1⟩
    · simp only [hb] at h
      have := Nat.eq_of_beq_eq_true hb
      have h1 := h.1; have h2 := h.2.1
      simp only [V.k] at h1 h2
      omega
  · rw [h4] at h; exact ⟨h.1, h.2.1⟩
theorem base_range {T ρ a x} (h : (base T a).den ρ x) (hc : choiceC (cls T a) = false) : gl T a % 256 ≤ x ∧ x ≤ gl T a / 256 % 256 :=
  baseV_range h hc
theorem no_choice {c : Nat} (h : c ≤ 3) : choiceC c = false := by
  cases hc : choiceC c
  · rfl
  · have := choice_ge hc; omega

theorem linkCell_ok {T T' : Nat} {sto sto' : Sto} {a x : Nat} {ρ ρ' : Nat → Nat} (h : linkCell T T' sto sto' a = true)
    (hv : (cellV T sto a).den ρ x) (h8 : x < 256) (he : Extra T a x) (hr : ρ' a = x)
    (hs : ∀ v, look sto' a = some v → v.den ρ' x) : (cellV T' sto' a).den ρ' x ∧ Extra T' a x := by
  unfold linkCell at h
  unfold cellV at hv ⊢
  cases h1 : look sto' a with
  | some v =>
    simp only [h1, Nat.ble_eq] at h
    exact ⟨hs v h1, extra3 h⟩
  | none =>
    simp only [h1] at h ⊢
    cases h2 : look sto a with
    | some v =>
      simp only [h2, Bool.and_eq_true, Nat.ble_eq] at h hv
      have hx := extra3 (T := T') (x := x) h.1
      exact ⟨base_ok (fun _ => ⟨Nat.le_trans h.2.1 hv.1, Nat.le_trans hv.2.1 h.2.2⟩) h8 (fun _ => hr) hx, hx⟩
    | none =>
      simp only [h2, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at h hv
      rcases h with h | ⟨h3, h4, h5, h6⟩
      · have hg := Nat.eq_of_beq_eq_true h
        have hc : cls T' a = cls T a := by unfold cls; rw [hg]
        have hx : Extra T' a x := by unfold Extra; rw [hc, ← hg]; exact he
        refine ⟨base_ok (fun h => ?_) h8 (fun _ => hr) hx, hx⟩
        rw [hc] at h; rw [← hg]; exact base_range hv h
      · have hx := extra3 (T := T') (x := x) h4
        have := base_range hv (no_choice h3)
        exact ⟨base_ok (fun _ => ⟨by omega, by omega⟩) h8 (fun _ => hr) hx, hx⟩

/-- the table entries of the `2 ^ k` cells from `a` -/
def chunk (T a k : Nat) : Nat := T >>> (24 * (a - 0x6000)) % 2 ^ (24 * 2 ^ k)
theorem chunk_gl {T T' a k i : Nat} (h : chunk T a k = chunk T' a k) (h0 : 0x6000 ≤ a) (h1 : a ≤ i) (h2 : i < a + 2 ^ k) : gl T i = gl T' i := by
  have key : ∀ T, gl T i = chunk T a k >>> (24 * (i - a)) % 2 ^ 24 := by
    intro T
    unfold gl
    rw [show (16777216 : Nat) = 2 ^ 24 from rfl]
    generalize h6 : (0x6000 : Nat) = z at *
    apply Nat.eq_of_testBit_eq
    intro j
    rw [show chunk T a k = T >>> (24 * (a - z)) % 2 ^ (24 * 2 ^ k) by rw [← h6]; rfl]
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases hj : j < 24
    · have e1 : 24 * (i - a) + j < 24 * 2 ^ k := by omega
      have e2 : 24 * (a - z) + (24 * (i - a) + j) = 24 * (i - z) + j := by omega
      simp only [hj, e1, decide_true, Bool.true_and, e2]
    · simp only [hj, decide_false, Bool.false_and]
  rw [key T, key T', h]
def noSto (sto : Sto) (a n : Nat) : Bool := sto.all fun p => Nat.blt p.1 a || Nat.ble (a + n) p.1
theorem noSto_ok {sto : Sto} {a n i : Nat} (h : noSto sto a n = true) (h1 : a ≤ i) (h2 : i < a + n) : look sto i = none := by
  cases hl : look sto i with
  | none => rfl
  | some v =>
    have := List.all_eq_true.1 h _ (look_mem hl)
    simp only [Bool.or_eq_true, blt_iff, Nat.ble_eq] at this
    omega
/-- `linkCell` for `2 ^ k` cells from `a`; equal parts of the tables are compared as whole numbers -/
def linkQ (T T' : Nat) (sto sto' : Sto) : Nat → Nat → Bool
  | 0, a => linkCell T T' sto sto' a
  | k + 1, a => (Nat.beq (chunk T a (k + 1)) (chunk T' a (k + 1)) && (noSto sto a (2 ^ (k + 1)) && noSto sto' a (2 ^ (k + 1)))) ||
      (linkQ T T' sto sto' k a && linkQ T T' sto sto' k (a + 2 ^ k))
theorem linkQ_ok {T T' : Nat} {sto sto' : Sto} {k a i : Nat} (h : linkQ T T' sto sto' k a = true) (h0 : 0x6000 ≤ a) (h1 : a ≤ i) (h2 : i < a + 2 ^ k) :
    linkCell T T' sto sto' i = true := by
  induction k generalizing a with
  | zero => have : i = a := by omega
            subst this; exact h
  | succ k ih =>
    simp only [linkQ, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨e, n1, n2⟩ | ⟨l, r⟩
    · have := chunk_gl (Nat.eq_of_beq_eq_true e) h0 h1 h2
      unfold linkCell
      rw [noSto_ok n1 h1 h2, noSto_ok n2 h1 h2, this]
      show (Nat.beq (gl T' i) (gl T' i) || _) = true
      rw [show Nat.beq (gl T' i) (gl T' i) = true from Nat.beq_refl _, Bool.true_or]
    · by_cases hc : i < a + 2 ^ k
      · exact ih l h0 h1 hc
      · exact ih r (by omega) (by omega) (by rw [Nat.pow_succ] at h2; omega)

/-- both runs of cells -/
def linkT (T T' : Nat) (sto sto' : Sto) : Bool :=
  linkQ T T' sto sto' 12 0x6000 && (linkQ T T' sto sto' 10 0x7400 && allT (fun a => Nat.beq (gl T' a) 0xFF00) 8 0x6B00)
theorem linkT_cell {T T' sto sto' a} (h : linkT T T' sto sto' = true) (ha : isCell a = true) : linkCell T T' sto sto' a = true := by
  simp only [linkT, Bool.and_eq_true] at h
  have : (0x6000 ≤ a ∧ a < 0x6C01) ∨ (0x7400 ≤ a ∧ a < 0x7800) := by
    simp only [isCell, Bool.or_eq_true] at ha
    rcases ha with ha | ha
    · have := isRam_iff.1 ha; omega
    · have := Nat.eq_of_beq_eq_true ha; unfold maskCell at this; omega
  rcases this with h1 | h1
  · exact linkQ_ok h.1 (by decide) h1.1 (by omega)
  · exact linkQ_ok h.2.1 (by decide) h1.1 (by omega)
theorem linkT_env {T T' sto sto' R ρ ram} (h : linkT T T' sto sto' = true) : Env R T' (reb R ρ ram) := by
  simp only [linkT, Bool.and_eq_true] at h
  refine ⟨fun a ha => reb_rom ha, fun a ha => ?_⟩
  have := inStk_iff.1 ha
  have h3 := allT_ok (i := a) h.2.2 this.1 (Nat.lt_of_lt_of_le this.2 (by decide))
  generalize gl T' a = g at h3 ⊢
  generalize 0xFF00 = n at h3 ⊢
  exact Nat.eq_of_beq_eq_true h3

def ghostSto (sto : Sto) : Bool := sto.all fun p => !inStk p.1 && (isCell p.1 && p.2.ghost)
/-- state `A` of one segment can be taken as the start state `A'` of another; the tables are compared by `linkT` -/
def linkG (A A' : AS) : Bool :=
  Nat.beq A.pc A'.pc && (subF A.f A'.f && (allF V.ghost A'.f && (subStk A.stk A'.stk && (A'.stk.all V.ghost && ghostSto A'.sto))))
def linkA (T : Nat) (A A' : AS) : Bool := linkG A A' && A'.sto.all fun p => (cellV T A.sto p.1).sub p.2

theorem SatStk.ghost {ρ ρ' ram : Nat → Nat} (hg : ∀ a, 0x10000 ≤ a → ρ' a = ρ a) : ∀ {l sp}, l.all V.ghost = true → SatStk ρ ram sp l → SatStk ρ' ram sp l
  | [], _, _, _ => trivial
  | v :: l, sp, h, hs => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact ⟨V.ghost_den hg h.1 hs.1, SatStk.ghost hg h.2 hs.2⟩

/-- what `linkT` checks, as a statement -/
def LinkP (T T' : Nat) (sto sto' : Sto) : Prop := (∀ a, isCell a = true → linkCell T T' sto sto' a = true) ∧ ∀ (R : Nat) (ρ ram : Nat → Nat), Env R T' (reb R ρ ram)
theorem linkT_P {T T' sto sto'} (h : linkT T T' sto sto' = true) : LinkP T T' sto sto' := ⟨fun _ ha => linkT_cell h ha, fun _ _ _ => linkT_env h⟩
/-- the cells named in `sto` or `sto'`, one by one; together with one comparison of the bare tables this is enough -/
def linkS (T T' : Nat) (sto sto' : Sto) : Bool := (sto.all fun p => linkCell T T' sto sto' p.1) && sto'.all fun p => linkCell T T' sto sto' p.1
theorem linkS_P {T T' sto sto'} (h0 : linkT T T' [] [] = true) (h : linkS T T' sto sto' = true) : LinkP T T' sto sto' := by
  simp only [linkS, Bool.and_eq_true] at h
  refine ⟨fun a ha => ?_, fun _ _ _ => linkT_env h0⟩
  cases h1 : look sto a with
  | some v => exact List.all_eq_true.1 h.1 _ (look_mem h1)
  | none =>
    cases h2 : look sto' a with
    | some v => exact List.all_eq_true.1 h.2 _ (look_mem h2)
    | none =>
      have h3 := linkT_cell h0 ha
      unfold linkCell at h3 ⊢
      rw [h1, h2]; exact h3

theorem link_genP {R T T' : Nat} {ρ : Nat → Nat} {b : Nat} {A A' : AS} {s : S} (hT : LinkP T T' A.sto A'.sto)
    (hA : linkG A A' = true) (hs : Sat R T ρ b A s) (h7 : ∀ p ∈ A'.sto, p.2.den ρ (s.m.ram p.1)) :
    Env R T' (reb R ρ s.m.ram) ∧ Sat R T' (reb R ρ s.m.ram) b A' s := by
  refine ⟨hT.2 _ _ _, ?_⟩
  simp only [linkG, Bool.and_eq_true] at hA
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hA
  have hg : ∀ a, 0x10000 ≤ a → reb R ρ s.m.ram a = ρ a := fun a ha => reb_gh ha
  have hk := subStk_ok h4 hs.stk
  have hst : ∀ p ∈ A'.sto, inStk p.1 = false ∧ isCell p.1 = true ∧ p.2.ghost = true := by
    intro p hp
    have := List.all_eq_true.1 h6 p hp
    simpa only [Bool.and_eq_true, Bool.not_eq_true'] using this
  have hcell : ∀ a, isCell a = true → reb R ρ s.m.ram a = s.m.ram a := by
    intro a ha
    have : 0x4000 ≤ a ∧ a < 0x10000 := by
      simp only [isCell, Bool.or_eq_true] at ha
      rcases ha with ha | ha
      · have := isRam_iff.1 ha; omega
      · have := Nat.eq_of_beq_eq_true ha; unfold maskCell at this; omega
    exact reb_ram this.1 this.2
  have hc : ∀ a, isCell a = true → (cellV T' A'.sto a).den (reb R ρ s.m.ram) (s.m.ram a) ∧ Extra T' a (s.m.ram a) := by
    intro a ha
    have hh := hs.cells a ha
    refine linkCell_ok (hT.1 a ha) hh.1 hh.2 (hs.ex a ha) (hcell a ha) ?_
    intro v hl
    have hm := look_mem hl
    exact V.ghost_den hg (hst _ hm).2.2 (h7 _ hm)
  have hb1 := hs.b1; have hb2 := hs.b2
  refine { rom := hs.rom, pc := ?_, f := ?_, sp := ?_, len := ?_, b1 := hb1, b2 := hb2, top := ?_, stk := ?_, cells := ?_, sto := ?_, v := ?_, ex := ?_ }
  · rw [hs.pc]; exact Nat.eq_of_beq_eq_true h1
  · intro q; exact V.ghost_den hg (allF_ok h3 q) (V.sub_ok (subF_ok h2 q) (hs.f q))
  · rw [hk.2]; exact hs.sp
  · rw [hk.2]; exact hs.len
  · intro a h h'; exact (reb_ram (by omega) (by omega)).symm
  · exact hk.1.ghost hg h5
  · intro a ha; exact ⟨(hc a ha).1, (hs.cells a ha).2⟩
  · intro a ha
    cases hl : look A'.sto a with
    | none => rfl
    | some v => have := (hst _ (look_mem hl)).1; simp only at this; rw [ha] at this; cases this
  · intro a ha _ _; exact (hcell a (isCell_ram ha)).symm
  · intro a ha; exact (hc a ha).2

theorem link_gen {R T T' : Nat} {ρ : Nat → Nat} {b : Nat} {A A' : AS} {s : S} (hT : linkT T T' A.sto A'.sto = true)
    (hA : linkG A A' = true) (hs : Sat R T ρ b A s) (h7 : ∀ p ∈ A'.sto, p.2.den ρ (s.m.ram p.1)) :
    Env R T' (reb R ρ s.m.ram) ∧ Sat R T' (reb R ρ s.m.ram) b A' s := link_genP (linkT_P hT) hA hs h7

theorem link_okP {R T T' : Nat} {ρ : Nat → Nat} {b : Nat} {A A' : AS} {s : S} (hT : LinkP T T' A.sto A'.sto)
    (hA : linkA T A A' = true) (hs : Sat R T ρ b A s) :
    Env R T' (reb R ρ s.m.ram) ∧ Sat R T' (reb R ρ s.m.ram) b A' s := by
  simp only [linkA, Bool.and_eq_true] at hA
  refine link_genP hT hA.1 hs fun p hp => ?_
  have h6 := hA.1
  simp only [linkG, Bool.and_eq_true] at h6
  have h6 := List.all_eq_true.1 h6.2.2.2.2.2 p hp
  simp only [Bool.and_eq_true] at h6
  exact V.sub_ok (List.all_eq_true.1 hA.2 _ hp) (hs.cells _ h6.2.1).1

theorem link_ok {R T T' : Nat} {ρ : Nat → Nat} {b : Nat} {A A' : AS} {s : S} (hT : linkT T T' A.sto A'.sto = true)
    (hA : linkA T A A' = true) (hs : Sat R T ρ b A s) :
    Env R T' (reb R ρ s.m.ram) ∧ Sat R T' (reb R ρ s.m.ram) b A' s := link_okP (linkT_P hT) hA hs

theorem Sat.goto {R T ρ b} {A : AS} {s : S} (hs : Sat R T ρ b A s) (n : Nat) : Sat R T ρ b { A with pc := n } { s with pc := n } :=
  { hs with pc := rfl }

/-! ### Into the handler -/
def rnum : R → Nat
  | .a => 0 | .b => 1 | .c => 2 | .d => 3 | .e => 4 | .h => 5 | .l => 6 | .xh => 7 | .xl => 8 | .yh => 9 | .yl => 10 | .sf => 11 | .zf => 12
  | .hf => 13 | .pf => 14 | .nf => 15 | .cy => 16 | .xf => 17 | .t => 18 | .u => 19
def regVal (f : File Nat) (n : Nat) : Nat :=
  match n with
  | 0 => f.a | 1 => f.b | 2 => f.c | 3 => f.d | 4 => f.e | 5 => f.h | 6 => f.l | 7 => f.xh | 8 => f.xl | 9 => f.yh | 10 => f.yl | 11 => f.sf
  | 12 => f.zf | 13 => f.hf | 14 => f.pf | 15 => f.nf | 16 => f.cy | 17 => f.xf | _ => 0
/-- name of a register, and of the two bytes of the program counter (18, 19), at the time of the interrupt -/
def gv (i lo hi : Nat) : V := ⟨lo, hi, 0, some (.v (0x10000 + i))⟩
def ghF : File V := ⟨gv 0 0 255, gv 1 0 255, gv 2 0 255, gv 3 0 255, gv 4 0 255, gv 5 0 255, gv 6 0 255, gv 7 0 255, gv 8 0 255, gv 9 0 255,
  gv 10 0 255, gv 11 0 1, gv 12 0 1, gv 13 0 1, gv 14 0 1, gv 15 0 1, gv 16 0 1, gv 17 0 0x28, .top, .top⟩
/-- the start of the handler -/
def entryA : AS := { pc := 0x66, f := ghF, stk := [gv 18 0 255, gv 19 0 255], sto := [] }
/-- memory, registers and program counter at the time of the interrupt -/
def snap (R : Nat) (s : S) (a : Nat) : Nat :=
  reb R (fun a => bif Nat.beq a 0x10012 then s.pc % 256 else bif Nat.beq a 0x10013 then s.pc / 256 else regVal s.f (a - 0x10000)) s.m.ram a
/-- `ρ` agrees with the interrupted state on the saved registers and on the part of the stack that belongs to the interrupted code -/
def Fr (R b : Nat) (s0 : S) (ρ : Nat → Nat) : Prop := (∀ a, 0x10000 ≤ a → ρ a = snap R s0 a) ∧ ∀ a, b ≤ a → a < 0x6C00 → ρ a = s0.m.ram a

theorem Fr.reb {R T b s0 ρ A s} (h : Fr R b s0 ρ) (hs : Sat R T ρ b A s) : Fr R b s0 (reb R ρ s.m.ram) := by
  have hb1 := hs.b1
  refine ⟨fun a ha => by rw [reb_gh ha]; exact h.1 a ha, fun a h1 h2 => ?_⟩
  rw [reb_ram (by omega) (by omega), hs.top a h1 h2]; exact h.2 a h1 h2

/-- The interrupted code has its stack base at the top of the stack page (6C00). -/
theorem nmi_ok {R T T' : Nat} {ρ : Nat → Nat} {A : AS} {s : S} (hT : linkT T T' [] [] = true) (hc : A.closed = true)
    (hs : Sat R T ρ 0x6C00 A s) :
    Env R T' (snap R s) ∧ Sat R T' (snap R s) s.sp entryA (nmi s) ∧ Fr R s.sp s (snap R s) := by
  have hE : Env R T' (snap R s) := linkT_env hT
  simp only [AS.closed, Bool.and_eq_true] at hc
  obtain ⟨_, ⟨hreg, _⟩, hemp, hlen, hpc⟩ := hc
  have hsto : A.sto = [] := List.isEmpty_iff.1 hemp
  have hlen := Nat.le_of_ble_eq_true hlen
  have hpc : s.pc < 0x4000 := by rw [hs.pc]; exact blt_iff.1 hpc
  have hsp := hs.sp
  have hcell : ∀ a, isCell a = true → snap R s a = s.m.ram a := by
    intro a ha
    have : 0x4000 ≤ a ∧ a < 0x10000 := by
      simp only [isCell, Bool.or_eq_true] at ha
      rcases ha with ha | ha
      · have := isRam_iff.1 ha; omega
      · have := Nat.eq_of_beq_eq_true ha; unfold maskCell at this; omega
    exact reb_ram this.1 this.2
  have hcc : ∀ a, isCell a = true → (cellV T' [] a).den (snap R s) (s.m.ram a) ∧ Extra T' a (s.m.ram a) := by
    intro a ha
    have hh := hs.cells a ha
    rw [hsto] at hh
    exact linkCell_ok (linkT_cell hT ha) hh.1 hh.2 (hs.ex a ha) (hcell a ha) (fun v h => by cases h)
  have hr : ∀ i, 0x10000 ≤ i → snap R s i = bif Nat.beq i 0x10012 then s.pc % 256 else bif Nat.beq i 0x10013 then s.pc / 256 else regVal s.f (i - 0x10000) :=
    fun i hi => reb_gh hi
  simp only [regsOk, Bool.and_eq_true, bitR, byteR, Nat.ble_eq] at hreg
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20⟩ := hreg
  have hf := hs.f
  simp only [xfKept, Bool.and_eq_true, Nat.ble_eq] at r1
  simp only [regsOk.isTop, Bool.and_eq_true] at r19 r20
  have hs0 : Sat R T' (snap R s) s.sp { pc := A.pc, f := ghF, stk := [], sto := [] } s := by
    refine { rom := hs.rom, pc := hs.pc, f := ?_, sp := by simp, len := by simp, b1 := by omega, b2 := by omega, top := ?_, stk := trivial, cells := ?_, sto := fun _ _ => rfl, v := ?_, ex := ?_ }
    · intro q
      have hq := (hf q).2.1
      have key : ∀ (i lo hi : Nat), lo = 0 → regVal s.f i ≤ hi → i < 18 → (gv i lo hi).den (snap R s) (regVal s.f i) := by
        intro i lo hi hl hh hi'
        refine ⟨by simp only [gv]; omega, hh, by simp [gv], fun e he => ?_⟩
        simp only [gv, Option.some.injEq] at he
        subst he
        simp only [E.ev]
        rw [hr _ (by omega)]
        rw [beq_f (by omega), beq_f (by omega), Nat.add_sub_cancel_left]; rfl
      cases q <;> simp only [File.get] at hq ⊢
      case a => exact key 0 0 255 rfl (Nat.le_trans hq r8) (by decide)
      case b => exact key 1 0 255 rfl (Nat.le_trans hq r9) (by decide)
      case c => exact key 2 0 255 rfl (Nat.le_trans hq r10) (by decide)
      case d => exact key 3 0 255 rfl (Nat.le_trans hq r11) (by decide)
      case e => exact key 4 0 255 rfl (Nat.le_trans hq r12) (by decide)
      case h => exact key 5 0 255 rfl (Nat.le_trans hq r13) (by decide)
      case l => exact key 6 0 255 rfl (Nat.le_trans hq r14) (by decide)
      case xh => exact key 7 0 255 rfl (Nat.le_trans hq r15) (by decide)
      case xl => exact key 8 0 255 rfl (Nat.le_trans hq r16) (by decide)
      case yh => exact key 9 0 255 rfl (Nat.le_trans hq r17) (by decide)
      case yl => exact key 10 0 255 rfl (Nat.le_trans hq r18) (by decide)
      case sf => exact key 11 0 1 rfl (Nat.le_trans hq r2) (by decide)
      case zf => exact key 12 0 1 rfl (Nat.le_trans hq r3) (by decide)
      case hf => exact key 13 0 1 rfl (Nat.le_trans hq r4) (by decide)
      case pf => exact key 14 0 1 rfl (Nat.le_trans hq r5) (by decide)
      case nf => exact key 15 0 1 rfl (Nat.le_trans hq r6) (by decide)
      case cy => exact key 16 0 1 rfl (Nat.le_trans hq r7) (by decide)
      case xf => exact key 17 0 0x28 rfl (Nat.le_trans hq r1.1) (by decide)
      case t =>
        have := Nat.eq_of_beq_eq_true r19.2.1
        exact ⟨Nat.zero_le _, by simp only [ghF, V.top]; omega, by simp [ghF, V.top], fun e he => by cases he⟩
      case u =>
        have := Nat.eq_of_beq_eq_true r20.2.1
        exact ⟨Nat.zero_le _, by simp only [ghF, V.top]; omega, by simp [ghF, V.top], fun e he => by cases he⟩
    · intro a h h'; exact (reb_ram (by omega) (by omega)).symm
    · intro a ha; exact ⟨(hcc a ha).1, (hs.cells a ha).2⟩
    · intro a ha _ _; exact (hcell a (isCell_ram ha)).symm
    · intro a ha; exact (hcc a ha).2
  have p1 := hs0.push hE (v := gv 19 0 255) (x := s.pc / 256)
    ⟨Nat.zero_le _, by simp only [gv]; omega, by simp [gv], fun e he => by
      simp only [gv, Option.some.injEq] at he; subst he; simp only [E.ev]; rw [hr _ (by omega)]; rfl⟩ (Nat.le_refl _) (Nat.zero_lt_succ _)
  have p2 := p1.push hE (v := gv 18 0 255) (x := s.pc % 256)
    ⟨Nat.zero_le _, by simp only [gv]; omega, by simp [gv], fun e he => by
      simp only [gv, Option.some.injEq] at he; subst he; simp only [E.ev]; rw [hr _ (by omega)]; rfl⟩ (Nat.le_refl _) (Nat.le_of_ble_eq_true rfl)
  have hn : Sat R T' (snap R s) s.sp entryA (nmi s) := by
    exact p2.goto 0x66
  refine ⟨hE, hn, fun a _ => rfl, fun a h1 h2 => ?_⟩
  exact reb_ram (by omega) (by omega)

/-! ### Back from the handler -/
def eF : E := let v (i : Nat) := E.v (0x10000 + i)
  let o (i n : Nat) (x : E) : E := .o2 .or (.o1 (.shl n) (v i)) x
  o 11 7 (o 12 6 (o 13 4 (o 14 2 (o 15 1 (.o2 .or (v 16) (.o2 .and (v 17) (.k 0x28)))))))
def isE (v : V) (e : E) : Bool := match v.e with | some e' => e'.beq e | none => false
theorem isE_ok {ρ v e x} (h : isE v e = true) (hv : V.den ρ v x) : x = e.ev ρ := by
  unfold isE at h
  split at h
  · rename_i e' he; rw [← E.beq_eq h]; exact (hv.2.2.2 e' he).symm
  · cases h

/-- before the last two instructions, POP AF and RET: the other registers are back, the rest is on the stack -/
def isExit (A : AS) : Bool :=
  let g (v : V) (i : Nat) : Bool := isE v (.v (0x10000 + i))
  Nat.beq A.pc 0xDE && (g A.f.b 1 && (g A.f.c 2 && (g A.f.d 3 && (g A.f.e 4 && (g A.f.h 5 && (g A.f.l 6 && (g A.f.xh 7 && (g A.f.xl 8 &&
    (g A.f.yh 9 && (g A.f.yl 10 && match A.stk with
      | [f, a, l, h] => isE f eF && (g a 0 && (g l 18 && g h 19))
      | _ => false))))))))))

/-- the byte F -/
def packF (sf zf hf pf nf cy xf : Nat) : Nat := sf <<< 7 ||| (zf <<< 6 ||| (hf <<< 4 ||| (pf <<< 2 ||| (nf <<< 1 ||| (cy ||| (xf &&& 0x28))))))
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem flags_back : ∀ sf, sf < 2 → ∀ zf, zf < 2 → ∀ hf, hf < 2 → ∀ pf, pf < 2 → ∀ nf, nf < 2 → ∀ cy, cy < 2 → ∀ xf, xf < 41 →
    bitn (packF sf zf hf pf nf cy xf) 7 = sf ∧ bitn (packF sf zf hf pf nf cy xf) 6 = zf ∧ bitn (packF sf zf hf pf nf cy xf) 4 = hf ∧
    bitn (packF sf zf hf pf nf cy xf) 2 = pf ∧ bitn (packF sf zf hf pf nf cy xf) 1 = nf ∧ bitn (packF sf zf hf pf nf cy xf) 0 = cy ∧
    packF sf zf hf pf nf cy xf &&& 0x28 = xf &&& 0x28 := by
  decide +kernel

/-- the registers of the interrupted code have sensible values -/
structure RegsIn (s0 : S) : Prop where
  sf : s0.f.sf < 2
  zf : s0.f.zf < 2
  hf : s0.f.hf < 2
  pf : s0.f.pf < 2
  nf : s0.f.nf < 2
  cy : s0.f.cy < 2
  xf : s0.f.xf < 41
  pc : s0.pc < 0x4000

/-- `s3` continues the interrupted code `s0`, with the memory of `s2` -/
structure Back (s0 s2 s3 : S) : Prop where
  ram : s3.m.ram = s2.m.ram
  rom : s3.m.rom = s2.m.rom
  sp : s3.sp = s0.sp
  pc : s3.pc = s0.pc
  f : ∀ q, q ≠ .t → q ≠ .u → q ≠ .xf → s3.f.get q = s0.f.get q
  xf : s3.f.xf = s0.f.xf &&& 0x28
  t : s3.f.t ≤ 255
  u : s3.f.u ≤ 255

def usAF : List U := [.pop .t, .set .sf (.o1 (.bit 7) (.r .t)), .set .zf (.o1 (.bit 6) (.r .t)), .set .hf (.o1 (.bit 4) (.r .t)),
      .set .pf (.o1 (.bit 2) (.r .t)), .set .nf (.o1 (.bit 1) (.r .t)), .set .cy (.o1 (.bit 0) (.r .t)),
      .set .xf (.o2 .and (.r .t) (.k 0x28)), .pop .a]

theorem ret_ok {R T : Nat} {ρ : Nat → Nat} {A : AS} {s0 s2 : S} (c1 : code (romb R) 0xDE = some (usAF, 0xDF))
    (c2 : code (romb R) 0xDF = some (uRet, 0xE0)) (hA : isExit A = true) (hs : Sat R T ρ s0.sp A s2) (hF : Fr R s0.sp s0 ρ) (hr : RegsIn s0)
    (hmode : s2.m.ram 0x600A = 0x0C) {n : Nat} (hk : ∀ j, j < n → ∀ s3, Back s0 s2 s3 → Ok j s3) : Ok n s2 := by
  simp only [isExit, Bool.and_eq_true] at hA
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, hA⟩ := hA
  split at hA
  case h_2 => cases hA
  rename_i f a l h hstk
  simp only [Bool.and_eq_true] at hA
  have hpc : s2.pc = 0xDE := by rw [hs.pc]; exact Nat.eq_of_beq_eq_true a0
  have hG : ∀ i, i < 20 → ρ (0x10000 + i) = snap R s0 (0x10000 + i) := fun i _ => hF.1 _ (by omega)
  have hsn : ∀ i, i < 18 → ρ (0x10000 + i) = regVal s0.f i := by
    intro i hi
    rw [hG i (by omega)]
    unfold snap
    rw [reb_gh (by omega), beq_f (by omega), beq_f (by omega), Nat.add_sub_cancel_left]; rfl
  have h18 : ρ 0x10012 = s0.pc % 256 := by
    have := hG 18 (by omega)
    rw [this]; unfold snap; rw [reb_gh (by omega)]; rfl
  have h19 : ρ 0x10013 = s0.pc / 256 := by
    have := hG 19 (by omega)
    rw [this]; unfold snap; rw [reb_gh (by omega)]; rfl
  have hst := hs.stk
  rw [hstk] at hst
  obtain ⟨d0, d1, d2, d3, _⟩ := hst
  have d0 := isE_ok hA.1 d0
  have d1 := isE_ok hA.2.1 d1
  have d2 := isE_ok hA.2.2.1 d2
  have d3 := isE_ok hA.2.2.2 d3
  have hsp := hs.sp; have hb1 := hs.b1; have hb2 := hs.b2
  rw [hstk] at hsp
  simp only [List.length_cons, List.length_nil] at hsp
  have ev0 : ∀ i, (E.v (0x10000 + i)).ev ρ = ρ (0x10000 + i) := fun _ => rfl
  rw [ev0, hsn 0 (by omega)] at d1
  have d2 : s2.m.ram (s2.sp + 1 + 1) = s0.pc % 256 := by rw [d2]; exact h18
  have d3 : s2.m.ram (s2.sp + 1 + 1 + 1) = s0.pc / 256 := by rw [d3]; exact h19
  have dF : s2.m.ram s2.sp = packF s0.f.sf s0.f.zf s0.f.hf s0.f.pf s0.f.nf s0.f.cy s0.f.xf := by
    rw [d0]
    simp only [eF, E.ev, ev1, ev2]
    rw [hsn 11 (by omega), hsn 12 (by omega), hsn 13 (by omega), hsn 14 (by omega), hsn 15 (by omega), hsn 16 (by omega), hsn 17 (by omega)]
    rfl
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := flags_back _ hr.sf _ hr.zf _ hr.hf _ hr.pf _ hr.nf _ hr.cy _ hr.xf
  rw [← dF] at b1 b2 b3 b4 b5 b6 b7
  have hreg : ∀ (v : V) (i x : Nat), i < 18 → isE v (.v (0x10000 + i)) = true → v.den ρ x → x = regVal s0.f i := by
    intro v i x hi h1 h2
    rw [isE_ok h1 h2, ev0, hsn i hi]
  have w1 : w16 (s2.sp + 1) = s2.sp + 1 := by unfold w16; omega
  have w2 : w16 (s2.sp + 1 + 1) = s2.sp + 1 + 1 := by unfold w16; omega
  have w3 : w16 (s2.sp + 1 + 1 + 1) = s2.sp + 1 + 1 + 1 := by unfold w16; omega
  have w4 : w16 (s2.sp + 1 + 1 + 1 + 1) = s2.sp + 1 + 1 + 1 + 1 := by unfold w16; omega
  have rr : ∀ (m : Mem) (a : Nat), 0x6B00 ≤ a → a < 0x6C00 → rd m a = m.ram a := fun m a h h' => ram_rd (isRam_iff.2 (.inl ⟨by omega, by omega⟩))
  cases n with
  | zero => trivial
  | succ n =>
  refine ⟨.inl hmode, fun _ => ⟨by rw [hpc]; decide, ?_⟩⟩
  intro s' hn
  cases hn with
  | nmi _ h2 => rw [hpc] at h2; cases h2
  | wild _ h1 =>
    rw [hs.rom, hpc, c1] at h1
    rcases h1 with h1 | h1
    · omega
    · cases h1
  | instr io x us nx _ h2 =>
  rw [hs.rom, hpc, c1] at h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h2
  obtain ⟨h2, h3⟩ := h2
  subst h2; subst h3
  simp only [usAF, runU, X.ev, ev1, ev2, File.put, File.get]
  rw [w1, w2, rr _ s2.sp (by omega) (by omega), rr _ (s2.sp + 1) (by omega) (by omega)]
  simp only
  rw [b1, b2, b3, b4, b5, b6, b7, d1]
  cases n with
  | zero => trivial
  | succ n =>
  refine ⟨.inl hmode, fun _ => ⟨by show (0xDF : Nat) ≠ goal; decide, ?_⟩⟩
  intro s' hn
  cases hn with
  | nmi _ h2 => cases h2
  | wild _ h1 =>
    simp only [hs.rom, c2] at h1
    rcases h1 with h1 | h1
    · omega
    · cases h1
  | instr io' x' us nx _ h2 =>
  simp only [hs.rom, c2, Option.some.injEq, Prod.mk.injEq] at h2
  obtain ⟨h2, h3⟩ := h2
  subst h2; subst h3
  refine hk n (by omega) _ ?_
  simp only [uRet, runU, X.ev, File.put, File.get]
  rw [w3, w4, rr _ (s2.sp + 1 + 1) (by omega) (by omega), rr _ (s2.sp + 1 + 1 + 1) (by omega) (by omega)]
  simp only [d2, d3]
  have hp := hr.pc
  refine ⟨rfl, rfl, by simp only; omega, by simp only; omega, ?_, rfl, by simp only; omega, by simp only; omega⟩
  intro q q1 q2 q3
  have hf := hs.f
  cases q <;> simp only [File.get] <;> try contradiction
  case b => exact hreg _ 1 _ (by omega) a1 (hf .b)
  case c => exact hreg _ 2 _ (by omega) a2 (hf .c)
  case d => exact hreg _ 3 _ (by omega) a3 (hf .d)
  case e => exact hreg _ 4 _ (by omega) a4 (hf .e)
  case h => exact hreg _ 5 _ (by omega) a5 (hf .h)
  case l => exact hreg _ 6 _ (by omega) a6 (hf .l)
  case xh => exact hreg _ 7 _ (by omega) a7 (hf .xh)
  case xl => exact hreg _ 8 _ (by omega) a8 (hf .xl)
  case yh => exact hreg _ 9 _ (by omega) a9 (hf .yh)
  case yl => exact hreg _ 10 _ (by omega) a10 (hf .yl)
  case a => rfl

/-- the interrupted code can go on where it was -/
theorem back_ok {R T T' : Nat} {ρ ρ0 : Nat → Nat} {A A0 : AS} {s0 s2 s3 : S} (hT : linkT T T' A.sto [] = true) (hc : A0.closed = true)
    (h0 : Sat R T' ρ0 0x6C00 A0 s0) (hs : Sat R T ρ s0.sp A s2) (hF : Fr R s0.sp s0 ρ) (hB : Back s0 s2 s3) :
    Env R T' (reb R ρ s3.m.ram) ∧ Sat R T' (reb R ρ s3.m.ram) 0x6C00 A0 s3 := by
  refine ⟨linkT_env hT, ?_⟩
  simp only [AS.closed, Bool.and_eq_true] at hc
  obtain ⟨hcf, ⟨hreg, hcs⟩, hemp, hlen, _⟩ := hc
  have hsto : A0.sto = [] := List.isEmpty_iff.1 hemp
  have hb1 := hs.b1
  have hcell : ∀ a, isCell a = true → reb R ρ s3.m.ram a = s2.m.ram a := by
    intro a ha
    have : 0x4000 ≤ a ∧ a < 0x10000 := by
      simp only [isCell, Bool.or_eq_true] at ha
      rcases ha with ha | ha
      · have := isRam_iff.1 ha; omega
      · have := Nat.eq_of_beq_eq_true ha; unfold maskCell at this; omega
    rw [reb_ram this.1 this.2, hB.ram]
  have hcc : ∀ a, isCell a = true → (cellV T' [] a).den (reb R ρ s3.m.ram) (s2.m.ram a) ∧ Extra T' a (s2.m.ram a) := by
    intro a ha
    have hh := hs.cells a ha
    exact linkCell_ok (linkT_cell hT ha) hh.1 hh.2 (hs.ex a ha) (hcell a ha) (fun v h => by cases h)
  have hsp : s0.sp + A0.stk.length = 0x6C00 := h0.sp
  -- the part of the stack above the base is as it was
  have htop : ∀ a, s0.sp ≤ a → a < 0x6C00 → s3.m.ram a = s0.m.ram a := by
    intro a h1 h2
    rw [hB.ram, hs.top a h1 h2]; exact hF.2 a h1 h2
  have hcl : ∀ {v : V} {x : Nat}, Vclosed v = true → v.den ρ0 x → v.den (reb R ρ s3.m.ram) x := by
    intro v x h1 h2
    refine ⟨h2.1, h2.2.1, h2.2.2.1, fun e he => ?_⟩
    have h3 := h2.2.2.2 e he
    unfold Vclosed at h1
    rw [he] at h1
    cases e with
    | k n => exact h3
    | _ => cases h1
  have hstk : ∀ (l : List V) (sp : Nat), s0.sp ≤ sp → sp + l.length = 0x6C00 → l.all Vclosed = true → SatStk ρ0 s0.m.ram sp l →
      SatStk (reb R ρ s3.m.ram) s3.m.ram sp l := by
    intro l
    induction l with
    | nil => intros; trivial
    | cons v l ih =>
      intro sp h1 h2 h3 h4
      simp only [List.all_cons, Bool.and_eq_true] at h3
      simp only [List.length_cons] at h2
      refine ⟨?_, ih (sp + 1) (by omega) (by omega) h3.2 h4.2⟩
      rw [htop sp h1 (by omega)]; exact hcl h3.1 h4.1
  simp only [regsOk, Bool.and_eq_true] at hreg
  obtain ⟨r1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r19, r20⟩ := hreg
  simp only [regsOk.isTop, Bool.and_eq_true] at r19 r20
  have htopV : ∀ (v : V) (x : Nat), x ≤ 255 → (Nat.beq v.lo 0 = true ∧ Nat.beq v.hi 255 = true ∧ Nat.beq v.z 0 = true ∧
      noE v = true) → v.den (reb R ρ s3.m.ram) x := by
    intro v x hx ⟨h1, h2, h3, h4⟩
    have h1 := Nat.eq_of_beq_eq_true h1; have h2 := Nat.eq_of_beq_eq_true h2; have h3 := Nat.eq_of_beq_eq_true h3
    refine ⟨by omega, by omega, by rw [h3]; simp, fun e he => ?_⟩
    unfold noE at h4; rw [he] at h4; cases h4
  refine { rom := by rw [hB.rom]; exact hs.rom, pc := by rw [hB.pc]; exact h0.pc, f := ?_, sp := by rw [hB.sp]; exact hsp, len := h0.len, b1 := h0.b1, b2 := h0.b2, top := ?_, stk := ?_, cells := ?_, sto := h0.sto, v := ?_, ex := ?_ }
  · intro q
    by_cases q1 : q = .t
    · subst q1; exact htopV _ _ hB.t r19
    by_cases q2 : q = .u
    · subst q2; exact htopV _ _ hB.u r20
    by_cases q3 : q = .xf
    · subst q3
      have h1 := h0.f .xf
      have h2 := allF_ok hcf .xf
      simp only [File.get] at h1 h2 ⊢
      rw [hB.xf]
      simp only [xfKept, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at r1
      obtain ⟨_, hz, r1⟩ := r1
      have hz := Nat.eq_of_beq_eq_true hz
      rcases r1 with r1 | ⟨r1, r2⟩
      · have r2 := Nat.eq_of_beq_eq_true r1.1
        have hle : s0.f.xf &&& 0x28 ≤ s0.f.xf := Nat.and_le_left
        refine ⟨by omega, Nat.le_trans hle h1.2.1, by rw [hz]; simp, fun e he => ?_⟩
        have := r1.2; unfold noE at this; rw [he] at this; cases this
      · have h3 := h1.eq r1
        have : s0.f.xf &&& 0x28 = s0.f.xf := by rw [h3]; exact Nat.eq_of_beq_eq_true r2
        rw [this]; exact hcl h2 h1
    rw [hB.f q q1 q2 q3]
    exact hcl (allF_ok hcf q) (h0.f q)
  · intro a h1 h2; omega
  · exact hB.sp ▸ hstk A0.stk s0.sp (Nat.le_refl _) hsp hcs h0.stk
  · intro a ha
    have hq : s3.m.ram a = s2.m.ram a := by rw [hB.ram]
    rw [hsto, hq]; exact ⟨(hcc a ha).1, (hs.cells a ha).2⟩
  · intro a ha _ _
    have hq : s3.m.ram a = s2.m.ram a := by rw [hB.ram]
    rw [hq]; exact (hcell a (isCell_ram ha)).symm
  · intro a ha; rw [hB.ram]; exact (hcc a ha).2
end DK
