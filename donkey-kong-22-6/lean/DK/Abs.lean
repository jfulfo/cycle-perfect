import DK.Machine
/-!
# Symbolic execution, and why it can be trusted

A symbolic value `V` stands for an unknown byte: a range, some bits known to be 0, and, if known, an exact expression `E` over the
memory at the start of the segment (`ρ`).  A symbolic state `A` holds such values for the registers, for the bytes the segment
has pushed, and for the *tracked* memory cells it has written.  For every other cell a fixed table `G` gives a range that holds at
all times; reading gives the range, and writing is allowed only inside it.

`astep` runs one instruction on a symbolic state and `astep_sound` says that the real machine ends in one of the results.
The idea (values that are either known expressions or unknown, results recomputed by the kernel) is taken from
`Dragster/Machine/Sym.lean` in the Dragster proof in this repository; ranges and the table are new.
-/
namespace DK

inductive E | k (n : Nat) | v (a : Nat) | rd (h l : E) | o1 (o : O1) (x : E) | o2 (o : O2) (x y : E) | o3 (o : O3) (x y z : E)
deriving DecidableEq, Repr, Inhabited

def E.ev (ρ : Nat → Nat) : E → Nat
  | .k n => n
  | .v a => ρ a
  | .rd h l => ρ (h.ev ρ * 256 + l.ev ρ)
  | .o1 o x => ev1 o (x.ev ρ)
  | .o2 o x y => ev2 o (x.ev ρ) (y.ev ρ)
  | .o3 o x y z => ev3 o (x.ev ρ) (y.ev ρ) (z.ev ρ)

def E.beq : E → E → Bool
  | .k n, .k m => Nat.beq n m
  | .v n, .v m => Nat.beq n m
  | .rd a b, .rd c d => a.beq c && b.beq d
  | .o1 o x, .o1 o' x' => decide (o = o') && x.beq x'
  | .o2 o x y, .o2 o' x' y' => decide (o = o') && (x.beq x' && y.beq y')
  | .o3 o x y z, .o3 o' x' y' z' => decide (o = o') && (x.beq x' && (y.beq y' && z.beq z'))
  | _, _ => false

theorem E.beq_eq : ∀ {a b : E}, a.beq b = true → a = b := by
  intro a
  induction a <;> intro b h <;> cases b <;> simp_all [E.beq]
  all_goals grind

structure V where
  lo : Nat
  hi : Nat
  /-- bits known to be 0 -/
  z : Nat
  e : Option E
deriving Repr, Inhabited

/-- `v` describes the number `x`. -/
def V.den (ρ : Nat → Nat) (v : V) (x : Nat) : Prop :=
  v.lo ≤ x ∧ x ≤ v.hi ∧ x &&& v.z = 0 ∧ ∀ e, v.e = some e → e.ev ρ = x

def V.k (n : Nat) : V := ⟨n, n, 0, some (.k n)⟩
def V.top : V := ⟨0, 255, 0, none⟩
def V.mk' (e : Option E) (p : Nat × Nat) : V := bif Nat.beq p.1 p.2 then .k p.1 else ⟨p.1, p.2, 0, e⟩

theorem V.den_k (ρ n) : (V.k n).den ρ n := by simp [V.den, V.k, E.ev]

theorem V.den_mk' {ρ e p x} (h : p.1 ≤ x ∧ x ≤ p.2) (he : ∀ e', e = some e' → e'.ev ρ = x) : (V.mk' e p).den ρ x := by
  unfold V.mk'
  cases hb : Nat.beq p.1 p.2
  · exact ⟨h.1, h.2, by simp, he⟩
  · have := Nat.eq_of_beq_eq_true hb
    have : x = p.1 := by omega
    subst this; exact V.den_k _ _

/-! ### Ranges -/
def r1 (o : O1) (a a' : Nat) : Nat × Nat := match o with
  | .sgn => (sgn a, sgn a')
  | .isz => (isz a', isz a)
  | .par => (0, 1)
  | .bit n => bif Nat.beq (a >>> n) (a' >>> n) then (bitn a n, bitn a n) else (0, 1)
  | .shl n => (a <<< n, a' <<< n)
  | .flip => (1 - a', 1 - a)

/-- a number of bits that is enough for both -/
def nbits (a b : Nat) : Nat := Nat.log2 (Nat.max a b) + 1

def r2 (o : O2) (a a' b b' : Nat) : Nat × Nat := match o with
  | .and => (bif Nat.blt a' 256 && Nat.blt b' 256 then a + b - 255 else 0, Nat.min a' b')
  | .or => (bif Nat.ble a b then b else a, 2 ^ nbits a' b' - 1)
  | .xor => (0, 2 ^ nbits a' b' - 1)
  | .shl8 => bif Nat.blt (2 * a' + b') 256 then (2 * a + b, 2 * a' + b')
      else bif Nat.ble 256 (2 * a + b) && Nat.blt (2 * a' + b') 512 then (2 * a + b - 256, 2 * a' + b' - 256) else (0, 255)
  | .shr8 => (a / 2 + 128 * b, a' / 2 + 128 * b')
  | .daaR => (0, 255)
  | .daaC => (0, 1)

def r3 (o : O3) (a a' b b' c c' : Nat) : Nat × Nat := match o with
  | .add8 => bif Nat.blt (a' + b' + c') 256 then (a + b + c, a' + b' + c')
      else bif Nat.ble 256 (a + b + c) && Nat.blt (a' + b' + c') 512 then (a + b + c - 256, a' + b' + c' - 256) else (0, 255)
  | .addC => (addC a b c, addC a' b' c')
  | .addH => (0, (30 + c') / 16)
  | .sub8 => bif Nat.ble (b' + c') a && Nat.blt a' 256 then (a - (b' + c'), a' - (b + c))
      else bif Nat.blt a' (b + c) && Nat.ble (b' + c') (a + 256) then (a + 256 - (b' + c'), a' + 256 - (b + c)) else (0, 255)
  | .subC => (subC a' b c, subC a b' c')
  | .pack => (4 * a + 2 * b + c, 4 * a' + 2 * b' + c')
  | .addV => (0, 1) | .subV => (0, 1) | .subH => (0, 1)

theorem sgn_le (a) : sgn a ≤ 1 := by unfold sgn; cases Nat.ble 128 a <;> simp
theorem bitn_le (a n) : bitn a n ≤ 1 := by unfold bitn; omega

theorem r1_ok (o a a' x) (h : a ≤ x) (h' : x ≤ a') : (r1 o a a').1 ≤ ev1 o x ∧ ev1 o x ≤ (r1 o a a').2 := by
  cases o with
  | sgn => simp only [r1, ev1, sgn, Bool.cond_eq_ite, Nat.ble_eq]; constructor <;> split <;> split <;> omega
  | isz => simp only [r1, ev1, isz, Bool.cond_eq_ite, Nat.beq_eq]; constructor <;> split <;> split <;> omega
  | par => simp only [r1, ev1, parity]; omega
  | bit n =>
    simp only [r1, ev1, Bool.cond_eq_ite, Nat.beq_eq]
    split
    · next he =>
      have h1 : a >>> n ≤ x >>> n := by simp only [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right h
      have h2 : x >>> n ≤ a' >>> n := by simp only [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right h'
      have : x >>> n = a >>> n := by omega
      simp [bitn, this]
    · have := bitn_le x n; omega
  | shl n =>
    simp only [r1, ev1, Nat.shiftLeft_eq]
    exact ⟨Nat.mul_le_mul_right _ h, Nat.mul_le_mul_right _ h'⟩
  | flip => simp only [r1, ev1]; omega

theorem lt_nbits {a b x y : Nat} (h : x ≤ a) (h' : y ≤ b) : x < 2 ^ nbits a b ∧ y < 2 ^ nbits a b := by
  have : Nat.max a b < 2 ^ nbits a b := Nat.lt_log2_self
  have h1 : a ≤ Nat.max a b := Nat.le_max_left ..
  have h2 : b ≤ Nat.max a b := Nat.le_max_right ..
  omega

def andLow : Nat → Nat → Bool
  | _, 0 => true
  | a, b + 1 => bif Nat.ble (a + b - 255) (a &&& b) then andLow a b else false
def andLows : Nat → Bool
  | 0 => true
  | a + 1 => bif andLow a 256 then andLows a else false
set_option maxRecDepth 100000 in
theorem and_low {a b : Nat} (ha : a < 256) (hb : b < 256) : a + b - 255 ≤ a &&& b := by
  have h : andLows 256 = true := by decide +kernel
  have h1 : ∀ n, andLows n = true → ∀ a, a < n → andLow a 256 = true := by
    intro n
    induction n with
    | zero => intro _ a h; omega
    | succ n ih =>
      intro h a ha
      simp only [andLows] at h
      cases hc : andLow n 256 <;> simp only [hc, cond, Bool.false_eq_true] at h
      by_cases he : a = n
      · subst he; exact hc
      · exact ih h a (by omega)
  have h2 : ∀ n, andLow a n = true → ∀ b, b < n → a + b - 255 ≤ a &&& b := by
    intro n
    induction n with
    | zero => intro _ a h; omega
    | succ n ih =>
      intro h b hb
      simp only [andLow] at h
      cases hc : Nat.ble (a + n - 255) (a &&& n) <;> simp only [hc, cond, Bool.false_eq_true] at h
      by_cases he : b = n
      · subst he; exact Nat.le_of_ble_eq_true hc
      · exact ih h b (by omega)
  exact h2 256 (h1 256 h a ha) b hb

theorem r2_ok (o a a' b b' x y) (h : a ≤ x) (h' : x ≤ a') (g : b ≤ y) (g' : y ≤ b') :
    (r2 o a a' b b').1 ≤ ev2 o x y ∧ ev2 o x y ≤ (r2 o a a' b b').2 := by
  cases o with
  | and =>
    simp only [r2, ev2]
    have h1 : x &&& y ≤ x := Nat.and_le_left
    have h2 : x &&& y ≤ y := Nat.and_le_right
    refine ⟨?_, Nat.le_min.2 ⟨by omega, by omega⟩⟩
    cases hc : (Nat.blt a' 256 && Nat.blt b' 256)
    · exact Nat.zero_le _
    · simp only [Bool.and_eq_true, Nat.blt_eq] at hc
      have h3 := @and_low x y (by omega) (by omega)
      have h4 : a + b - 255 ≤ x + y - 255 := Nat.sub_le_sub_right (Nat.add_le_add h g) _
      simp only [cond]; exact Nat.le_trans h4 h3
  | or =>
    have := lt_nbits h' g'
    have := Nat.or_lt_two_pow this.1 this.2
    have h1 : x ≤ x ||| y := Nat.left_le_or
    have h2 : y ≤ x ||| y := Nat.right_le_or
    simp only [r2, ev2]
    refine ⟨?_, by omega⟩
    cases Nat.ble a b <;> simp only [cond] <;> omega
  | xor =>
    have := lt_nbits h' g'
    have := Nat.xor_lt_two_pow this.1 this.2
    simp only [r2, ev2]; omega
  | shl8 =>
    simp only [r2, ev2, shl8, Bool.cond_eq_ite, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
    split
    · omega
    · split <;> omega
  | shr8 => simp only [r2, ev2, shr8]; omega
  | daaR =>
    simp only [r2, ev2, daaR, add8, sub8]
    refine ⟨Nat.zero_le _, ?_⟩
    generalize (bif _ then 6 else 0) + 96 * daaC x y = q
    cases Nat.beq (y / 4) 0 <;> simp only [cond] <;> omega
  | daaC =>
    simp only [r2, ev2, daaC, Bool.cond_eq_ite]
    refine ⟨Nat.zero_le _, ?_⟩
    split
    · omega
    · split <;> omega

theorem r3_ok (o a a' b b' c c' x y w) (h : a ≤ x) (h' : x ≤ a') (g : b ≤ y) (g' : y ≤ b') (i : c ≤ w) (i' : w ≤ c') :
    (r3 o a a' b b' c c').1 ≤ ev3 o x y w ∧ ev3 o x y w ≤ (r3 o a a' b b' c c').2 := by
  cases o with
  | add8 =>
    simp only [r3, ev3, add8, Bool.cond_eq_ite, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
    split
    · omega
    · split <;> omega
  | addC => simp only [r3, ev3, addC, Bool.cond_eq_ite, Nat.ble_eq]; constructor <;> split <;> split <;> omega
  | addH => simp only [r3, ev3, addH]; omega
  | addV => exact ⟨Nat.zero_le _, sgn_le _⟩
  | sub8 =>
    simp only [r3, ev3, sub8, Bool.cond_eq_ite, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
    split
    · omega
    · split <;> omega
  | subC => simp only [r3, ev3, subC, Bool.cond_eq_ite, Nat.ble_eq]; constructor <;> split <;> split <;> omega
  | subH => simp only [r3, ev3, subH, Bool.cond_eq_ite, Nat.ble_eq]; refine ⟨Nat.zero_le _, ?_⟩; split <;> omega
  | subV => exact ⟨Nat.zero_le _, sgn_le _⟩
  | pack => simp only [r3, ev3]; omega

/-! ### Operations on symbolic values -/
def oe1 (o : O1) : Option E → Option E | some x => some (.o1 o x) | none => none
def oe2 (o : O2) : Option E → Option E → Option E | some x, some y => some (.o2 o x y) | _, _ => none
def oe3 (o : O3) : Option E → Option E → Option E → Option E | some x, some y, some z => some (.o3 o x y z) | _, _, _ => none

/-- the operation picks a bit that is known to be 0 -/
def offBit (o : O1) (z : Nat) : Bool := match o with | .bit n => Nat.beq (z >>> n % 2) 1 | _ => false
def a1 (o : O1) (x : V) : V := bif Nat.beq x.lo x.hi then .k (ev1 o x.lo) else bif offBit o x.z then .k 0 else
  .mk' (oe1 o x.e) (r1 o x.lo x.hi)
def isAnd : O2 → Bool | .and => true | _ => false
def a2 (o : O2) (x y : V) : V :=
  bif isAnd o && (Nat.beq y.lo y.hi && Nat.beq (y.lo &&& x.z) y.lo) then .k 0 else
  .mk' (oe2 o x.e y.e) (bif Nat.beq x.lo x.hi && Nat.beq y.lo y.hi then (ev2 o x.lo y.lo, ev2 o x.lo y.lo)
    else r2 o x.lo x.hi y.lo y.hi)
def a3 (o : O3) (x y w : V) : V :=
  .mk' (oe3 o x.e y.e w.e) (bif Nat.beq x.lo x.hi && (Nat.beq y.lo y.hi && Nat.beq w.lo w.hi) then
      (ev3 o x.lo y.lo w.lo, ev3 o x.lo y.lo w.lo)
    else r3 o x.lo x.hi y.lo y.hi w.lo w.hi)

theorem V.den.eq {ρ v x} (h : V.den ρ v x) (hb : Nat.beq v.lo v.hi = true) : x = v.lo := by
  have := Nat.eq_of_beq_eq_true hb; have := h.1; have := h.2.1; omega

theorem a1_ok {ρ o v x} (h : V.den ρ v x) : (a1 o v).den ρ (ev1 o x) := by
  unfold a1
  cases hb : Nat.beq v.lo v.hi
  · cases ho : offBit o v.z
    case true =>
      cases o <;> simp only [offBit, Bool.false_eq_true] at ho
      rename_i n
      have hz := Nat.eq_of_beq_eq_true ho
      have h0 := congrArg (fun k => Nat.testBit k n) h.2.2.1
      simp only [Nat.testBit_and, Nat.zero_testBit] at h0
      have hz' : v.z.testBit n = true := by simp [Nat.testBit, Nat.one_and_eq_mod_two, hz]
      rw [hz', Bool.and_true] at h0
      have : ev1 (.bit n) x = 0 := by
        simp only [Nat.testBit, Nat.one_and_eq_mod_two, bne_eq_false_iff_eq] at h0
        exact h0
      simp only [cond, this]; exact V.den_k _ _
    refine V.den_mk' (r1_ok o _ _ _ h.1 h.2.1) ?_
    intro e' he
    cases hv : v.e with
    | none => simp [hv, oe1] at he
    | some e => simp only [hv, oe1, Option.some.injEq] at he; subst he; simp [E.ev, h.2.2.2 _ hv]
  · rw [h.eq hb]; exact V.den_k _ _

theorem a2_ok {ρ o v w x y} (h : V.den ρ v x) (g : V.den ρ w y) : (a2 o v w).den ρ (ev2 o x y) := by
  unfold a2
  cases hc : (isAnd o && (Nat.beq w.lo w.hi && Nat.beq (w.lo &&& v.z) w.lo))
  · refine V.den_mk' ?_ ?_
    · cases hb : (Nat.beq v.lo v.hi && Nat.beq w.lo w.hi)
      · exact r2_ok o _ _ _ _ _ _ h.1 h.2.1 g.1 g.2.1
      · simp only [Bool.and_eq_true] at hb
        rw [h.eq hb.1, g.eq hb.2]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · intro e' he
      cases hv : v.e <;> cases hw : w.e <;> simp only [hv, hw, oe2, Option.some.injEq, reduceCtorEq] at he
      subst he; simp [E.ev, h.2.2.2 _ hv, g.2.2.2 _ hw]
  · simp only [Bool.and_eq_true] at hc
    have ho : o = .and := by cases o <;> simp_all [isAnd]
    subst ho
    have hy := g.eq hc.2.1
    have hz : y &&& v.z = y := by rw [hy]; exact Nat.eq_of_beq_eq_true hc.2.2
    have : x &&& y = 0 := by
      rw [← hz, Nat.and_comm y, ← Nat.and_assoc, h.2.2.1, Nat.zero_and]
    simp only [cond, ev2, this]; exact V.den_k _ _

theorem a3_ok {ρ o v w r x y z} (h : V.den ρ v x) (g : V.den ρ w y) (i : V.den ρ r z) :
    (a3 o v w r).den ρ (ev3 o x y z) := by
  unfold a3
  refine V.den_mk' ?_ ?_
  · cases hb : (Nat.beq v.lo v.hi && (Nat.beq w.lo w.hi && Nat.beq r.lo r.hi))
    · exact r3_ok o _ _ _ _ _ _ _ _ _ h.1 h.2.1 g.1 g.2.1 i.1 i.2.1
    · simp only [Bool.and_eq_true] at hb
      rw [h.eq hb.1, g.eq hb.2.1, i.eq hb.2.2]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · intro e' he
    cases hv : v.e <;> cases hw : w.e <;> cases hr : r.e <;> simp only [hv, hw, hr, oe3, Option.some.injEq, reduceCtorEq] at he
    subst he; simp [E.ev, h.2.2.2 _ hv, g.2.2.2 _ hw, i.2.2.2 _ hr]

def X.av (f : File V) : X → V
  | .k n => .k n
  | .r q => f.get q
  | .o1 o x => a1 o (x.av f)
  | .o2 o x y => a2 o (x.av f) (y.av f)
  | .o3 o x y z => a3 o (x.av f) (y.av f) (z.av f)

theorem X.av_ok {ρ} {F : File V} {f : File Nat} (h : ∀ q, (F.get q).den ρ (f.get q)) (x : X) : (x.av F).den ρ (x.ev f) := by
  induction x with
  | k n => exact V.den_k _ _
  | r q => exact h q
  | o1 o x ih => exact a1_ok ih
  | o2 o x y ih ih' => exact a2_ok ih ih'
  | o3 o x y z ih ih' ih'' => exact a3_ok ih ih' ih''

theorem File.get_put {α} (f : File α) (v : α) (q r : R) : (f.put v q).get r = if r = q then v else f.get r := by
  cases q <;> cases r <;> rfl

/-! ### Memory -/
/-- Entry of the table for a cell: lowest value, highest value, class: 0 shared, 1 tracked, 2 tracked and never written,
3 never written but without an exact expression (for code that can be interrupted), 4 shared, a value of a small set,
5 shared, always even, 6 shared, a value of the range or 0. -/
def gl (T a : Nat) : Nat := T >>> (24 * (a - 0x6000)) % 16777216
def cls (T a : Nat) : Nat := gl T a / 65536
def exactC (c : Nat) : Bool := Nat.beq c 1 || Nat.beq c 2
/-- never written except through `sto` -/
def keptC (c : Nat) : Bool := exactC c || Nat.beq c 3
/-- cells with a short list of alternatives, split when they are read -/
def choiceC (c : Nat) : Bool := Nat.beq c 4 || Nat.beq c 6
/-- the values `n, n+1, ..` whose bit is set -/
def bitsOf (g : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | k + 1, n => bif Nat.beq (g >>> n % 2) 1 then (n, n) :: bitsOf g k (n + 1) else bitsOf g k (n + 1)
/-- the alternatives, as ranges; class 4: `g` is a set of values, and FF; class 6: 0 or the range -/
def alts (c g : Nat) : List (Nat × Nat) :=
  bif Nat.beq c 4 then (255, 255) :: bitsOf g 16 0 else [(g % 256, g / 256 % 256), (0, 0)]
def baseV (a c l h : Nat) : V :=
  bif Nat.ble 4 c then bif choiceC c then ⟨0, 255, 0, none⟩ else ⟨l, h, 1, none⟩
  else .mk' (bif exactC c then some (.v a) else none) (l, h)
def base (T a : Nat) : V := baseV a (cls T a) (gl T a % 256) (gl T a / 256 % 256)
/-- what the choice classes and class 5 add to the range -/
def ExtraV (c g x : Nat) : Prop :=
  (choiceC c = true → ∃ p ∈ alts c g, p.1 ≤ x ∧ x ≤ p.2) ∧ (4 ≤ c → choiceC c = false → x &&& 1 = 0)
def Extra (T a x : Nat) : Prop := ExtraV (cls T a) (gl T a) x

abbrev Sto := List (Nat × V)
def look : Sto → Nat → Option V
  | [], _ => none
  | (b, v) :: l, a => bif Nat.beq a b then some v else look l a
def cellV (T : Nat) (sto : Sto) (a : Nat) : V := match look sto a with | some v => v | none => base T a

def inStk (a : Nat) : Bool := within 0x6B00 0x6C00 a
def isCell (a : Nat) : Bool := isRam a || Nat.beq a maskCell

/-- condition on the memory at the start of the segment: `lo ≤ e ≤ hi` -/
structure C where
  e : E
  lo : Nat
  hi : Nat
deriving Repr, Inhabited
def C.ok (ρ : Nat → Nat) (c : C) : Prop := c.lo ≤ c.e.ev ρ ∧ c.e.ev ρ ≤ c.hi
def addCond (cs : List C) (v : V) (lo hi : Nat) : List C := match v.e with | some e => ⟨e, lo, hi⟩ :: cs | none => cs

/-- symbolic machine state -/
structure AS where
  f : File V
  /-- bytes above the stack pointer, up to the base of the segment -/
  stk : List V
  sto : Sto
  pc : Nat
deriving Repr, Inhabited

def SatStk (ρ ram : Nat → Nat) : Nat → List V → Prop
  | _, [] => True
  | sp, v :: l => v.den ρ (ram sp) ∧ SatStk ρ ram (sp + 1) l

/-- fixed facts of a segment: the ROM is visible in `ρ`, and the table leaves the stack page free -/
structure Env (R T : Nat) (ρ : Nat → Nat) : Prop where
  rom : ∀ a, a < 0x4000 → ρ a = romb R a
  stk : ∀ a, inStk a = true → gl T a = 0xFF00

structure Sat (R T : Nat) (ρ : Nat → Nat) (b : Nat) (A : AS) (s : S) : Prop where
  rom : s.m.rom = R
  pc : s.pc = A.pc
  f : ∀ q, (A.f.get q).den ρ (s.f.get q)
  sp : s.sp + A.stk.length = b
  len : A.stk.length ≤ 0x80
  b1 : 0x6BC0 ≤ b
  b2 : b ≤ 0x6C00
  /-- the stack above the base belongs to the interrupted code -/
  top : ∀ a, b ≤ a → a < 0x6C00 → s.m.ram a = ρ a
  stk : SatStk ρ s.m.ram s.sp A.stk
  cells : ∀ a, isCell a = true → (cellV T A.sto a).den ρ (s.m.ram a) ∧ s.m.ram a < 256
  sto : ∀ a, inStk a = true → look A.sto a = none
  v : ∀ a, isRam a = true → keptC (cls T a) = true → look A.sto a = none → s.m.ram a = ρ a
  ex : ∀ a, isCell a = true → Extra T a (s.m.ram a)

/-- all addresses from `a`, `n` of them, satisfy `p` -/
def allB (p : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | a, n + 1 => bif p a then allB p (a + 1) n else false
theorem allB_ok {p n a i} (h : allB p a n = true) (h1 : a ≤ i) (h2 : i < a + n) : p i = true := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    simp only [allB] at h
    cases hp : p a <;> simp only [hp, cond, Bool.false_eq_true] at h
    by_cases he : i = a
    · subst he; exact hp
    · exact ih h (by omega) (by omega)

/-- lowest and highest value over a run of addresses -/
def lmin (a b : Nat) : Nat := bif Nat.ble a b then a else b
def lmax (a b : Nat) : Nat := bif Nat.ble a b then b else a
theorem lmin_le (a b) : lmin a b ≤ a ∧ lmin a b ≤ b := by
  simp only [lmin, Bool.cond_eq_ite, Nat.ble_eq]; split <;> omega
theorem le_lmax (a b) : a ≤ lmax a b ∧ b ≤ lmax a b := by
  simp only [lmax, Bool.cond_eq_ite, Nat.ble_eq]; split <;> omega
def joinB (p : Nat → V) : Nat → Nat → Nat → Nat → Nat × Nat
  | _, 0, lo, hi => (lo, hi)
  | a, n + 1, lo, hi => let v := p a; joinB p (a + 1) n (lmin lo v.lo) (lmax hi v.hi)
theorem joinB_mono (p n a lo hi) : (joinB p a n lo hi).1 ≤ lo ∧ hi ≤ (joinB p a n lo hi).2 := by
  induction n generalizing a lo hi with
  | zero => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | succ n ih =>
    have := ih (a + 1) (lmin lo (p a).lo) (lmax hi (p a).hi)
    have h1 := lmin_le lo (p a).lo
    have h2 := le_lmax hi (p a).hi
    simp only [joinB]; omega
theorem joinB_ok {p n a lo hi i} (h1 : a ≤ i) (h2 : i < a + n) :
    (joinB p a n lo hi).1 ≤ (p i).lo ∧ (p i).hi ≤ (joinB p a n lo hi).2 := by
  induction n generalizing a lo hi with
  | zero => omega
  | succ n ih =>
    by_cases he : i = a
    · subst he
      have := joinB_mono p n (i + 1) (lmin lo (p i).lo) (lmax hi (p i).hi)
      have h1 := lmin_le lo (p i).lo
      have h2 := le_lmax hi (p i).hi
      simp only [joinB]; omega
    · simp only [joinB]; exact ih (by omega) (by omega)

def oerd : Option E → Option E → Option E | some x, some y => some (.rd x y) | _, _ => none

def fresh (sto : Sto) (a : Nat) : Bool := match look sto a with | some _ => false | none => true
/-- `a` is a tracked cell that the segment has not written -/
def pure? (T : Nat) (sto : Sto) (a : Nat) : Bool :=
  isRam a && (fresh sto a && keptC (cls T a))

/-- the byte at some address from `a` to `a'`; `e` is the exact expression for tracked memory -/
def rdA (R T : Nat) (s : AS) (e : Option E) (a a' : Nat) : V :=
  bif Nat.beq a a' then
    bif isRom a then .k (romb R a)
    else bif isRam a then cellV T s.sto a else ⟨0, 255, offBits a, none⟩
  else bif isRom a' then
    .mk' e (bif Nat.ble (a' - a) 256 then joinB (fun b => .k (romb R b)) a (a' + 1 - a) 255 0 else (0, 255))
  else
    .mk' (bif allB (pure? T s.sto) a (a' + 1 - a) then e else none)
      (bif Nat.ble (a' - a) 64 && allB isRam a (a' + 1 - a) then joinB (cellV T s.sto) a (a' + 1 - a) 255 0 else (0, 255))
def rdV (R T : Nat) (s : AS) (h l : V) : V :=
  rdA R T s (oerd h.e l.e) (h.lo * 256 + l.lo) (h.hi * 256 + l.hi)

/-- `v` lies in the table's range of the shared cell `a` -/
def fitsV (c g : Nat) (v : V) : Bool :=
  bif choiceC c then (alts c g).any fun p => Nat.ble p.1 v.lo && Nat.ble v.hi p.2
  else (Nat.ble (g % 256) v.lo && Nat.ble v.hi (g / 256 % 256)) && (Nat.ble c 3 || (Nat.beq v.lo v.hi && Nat.beq (v.lo &&& 1) 0))
def fits (T : Nat) (v : V) (a : Nat) : Bool :=
  isRam a && (!inStk a && (!keptC (cls T a) && (Nat.ble v.hi 255 && fitsV (cls T a) (gl T a) v)))

def stoPut (sto : Sto) (a : Nat) (v : V) : Sto := (a, v) :: sto.filter fun p => !Nat.beq p.1 a

def wrA (T : Nat) (s : AS) (v : V) (a a' : Nat) : Option AS :=
  bif Nat.beq a a' then
    bif isRam a then
      bif !inStk a && (Nat.beq (cls T a) 1 && Nat.ble v.hi 255) then some { s with sto := stoPut s.sto a v }
      else bif fits T v a && fresh s.sto a then some s else none
    else bif Nat.beq a 0x7D84 then
      bif Nat.beq (cls T maskCell) 1 then some { s with sto := stoPut s.sto maskCell (a2 .and v (.k 1)) } else none
    else some s
  else bif Nat.blt a' 0x4000 then some s   -- the ROM ignores writes
  else bif allB (fun b => fits T v b && fresh s.sto b) a (a' + 1 - a) then some s else none
def wrV (T : Nat) (s : AS) (h l v : V) : Option AS := wrA T s v (h.lo * 256 + l.lo) (h.hi * 256 + l.hi)

/-! ### One instruction -/
/-- a cell with alternatives: reading it makes one case for each -/
def codeC (T : Nat) (sto : Sto) (a : Nat) : Bool := isRam a && (choiceC (cls T a) && fresh sto a)
def catO {α β} (f : α → Option (List β)) : List α → Option (List β)
  | [] => some []
  | a :: l => match f a, catO f l with | some x, some y => some (x ++ y) | _, _ => none
theorem catO_ok {α β} {f : α → Option (List β)} {l r} (h : catO f l = some r) {a} (ha : a ∈ l) : ∃ x, f a = some x ∧ ∀ b ∈ x, b ∈ r := by
  induction l generalizing r with
  | nil => cases ha
  | cons c l ih =>
    simp only [catO] at h
    split at h
    case h_2 => cases h
    rename_i x y hx hy
    simp only [Option.some.injEq] at h
    subst h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨x, hx, fun b hb => List.mem_append_left _ hb⟩
    · obtain ⟨z, hz, hz'⟩ := ih hy ha
      exact ⟨z, hz, fun b hb => List.mem_append_right _ (hz' b hb)⟩
def aU (R T : Nat) : List U → AS → List C → Option (List (List C × AS))
  | [], s, cs => some [(cs, s)]
  | .set q x :: us, s, cs => aU R T us { s with f := s.f.put (x.av s.f) q } cs
  | .ld q h l :: us, s, cs => let h := h.av s.f; let l := l.av s.f
    bif Nat.beq h.lo h.hi && (Nat.beq l.lo l.hi && codeC T s.sto (h.lo * 256 + l.lo)) then
      catO (fun p => aU R T us { s with f := s.f.put (.mk' none p) q } cs) (alts (cls T (h.lo * 256 + l.lo)) (gl T (h.lo * 256 + l.lo)))
    else aU R T us { s with f := s.f.put (rdV R T s h l) q } cs
  | .st h l v :: us, s, cs => match wrV T s (h.av s.f) (l.av s.f) (v.av s.f) with
    | some s' => aU R T us s' cs
    | none => none
  | .push x :: us, s, cs => let v := x.av s.f
    bif Nat.ble v.hi 255 && Nat.blt s.stk.length 0x80 then aU R T us { s with stk := v :: s.stk } cs else none
  | .pop q :: us, s, cs => match s.stk with
    | v :: l => aU R T us { s with stk := l, f := s.f.put v q } cs
    | [] => none
  | .incsp :: us, s, cs => match s.stk with
    | _ :: l => aU R T us { s with stk := l } cs
    | [] => none
  | .setsp _ :: _, _, _ => none
  | .xy :: us, s, cs => aU R T us { s with f := s.f.put ⟨0, 0x28, 0, none⟩ .xf } cs
  | .when x :: us, s, cs => let v := x.av s.f
    bif Nat.beq v.hi 0 then some [(cs, s)]
    else bif Nat.ble v.hi 1 then
      bif Nat.beq v.lo 1 then aU R T us s cs
      else match aU R T us s (addCond cs v 1 1) with
        | some l => some ((addCond cs v 0 0, s) :: l)
        | none => none
    else none
  | .goto n :: us, s, cs => aU R T us { s with pc := n } cs
  | .jump h l :: us, s, cs => let h := h.av s.f; let l := l.av s.f
    bif Nat.beq h.lo h.hi && Nat.beq l.lo l.hi then aU R T us { s with pc := h.lo * 256 + l.lo } cs else none

/-! ### Soundness -/
theorem look_put (sto a v b) : look (stoPut sto a v) b = if b = a then some v else look sto b := by
  simp only [stoPut, look]
  cases hb : Nat.beq b a
  · have hne := Nat.ne_of_beq_eq_false hb
    simp only [cond, hne, ite_false]
    induction sto with
    | nil => rfl
    | cons p l ih =>
      obtain ⟨c, w⟩ := p
      simp only [List.filter]
      cases hc : Nat.beq c a
      · simp only [Bool.not_false, look, ih]
      · have := Nat.eq_of_beq_eq_true hc
        subst this
        simp only [Bool.not_true, look, hb, cond, ih]
  · have := Nat.eq_of_beq_eq_true hb
    simp [this]

theorem blt_iff {a b} : Nat.blt a b = true ↔ a < b := by simp only [Nat.blt_eq]
theorem isRom_iff {a} : isRom a = true ↔ a < 0x4000 := by
  unfold isRom; rw [within_iff]; omega
theorem isRam_iff {a} : isRam a = true ↔ (0x6000 ≤ a ∧ a < 0x6C00) ∨ (0x7400 ≤ a ∧ a < 0x7800) := by
  unfold isRam; rw [Bool.or_eq_true, within_iff, within_iff]
theorem inStk_iff {a} : inStk a = true ↔ (0x6B00 ≤ a ∧ a < 0x6C00) := by
  unfold inStk; exact within_iff

theorem SatStk.upd {ρ ram a v} : ∀ {l sp}, SatStk ρ ram sp l → (a < sp ∨ sp + l.length ≤ a) → SatStk ρ (upd ram a v) sp l := by
  intro l
  induction l with
  | nil => intros; trivial
  | cons w l ih =>
    intro sp h ha
    simp only [List.length_cons] at ha
    refine ⟨?_, ih h.2 (by omega)⟩
    have : Nat.beq sp a = false := by
      cases hb : Nat.beq sp a
      · rfl
      · have := Nat.eq_of_beq_eq_true hb; omega
    simp only [DK.upd, this, cond]; exact h.1

theorem base_aux {ρ : Nat → Nat} {a x l h' c : Nat} (h : l ≤ x ∧ x ≤ h') (he : exactC c = true → ρ a = x) :
    (V.mk' (bif exactC c then some (.v a) else none) (l, h')).den ρ x := by
  refine V.den_mk' h ?_
  intro e' he'
  cases hb : exactC c
  · simp [hb] at he'
  · simp only [hb, cond, Option.some.injEq] at he'
    subst he'
    exact he hb
theorem mod256 (n : Nat) : n % 256 < 256 := Nat.mod_lt _ (by decide)
theorem choice_ge {c : Nat} (h : choiceC c = true) : 4 ≤ c := by
  simp only [choiceC, Bool.or_eq_true] at h
  rcases h with h | h
  · have := Nat.eq_of_beq_eq_true h; omega
  · have := Nat.eq_of_beq_eq_true h; omega
theorem baseV_ok {ρ : Nat → Nat} {a x c l h' g : Nat} (h : choiceC c = false → l ≤ x ∧ x ≤ h') (h8 : x < 256)
    (he : exactC c = true → ρ a = x) (hx : ExtraV c g x) : (baseV a c l h').den ρ x := by
  have h2 := hx.2
  unfold baseV
  cases h4 : Nat.ble 4 c
  · refine base_aux (h ?_) he
    cases h6 : choiceC c
    · rfl
    · have h5 : Nat.ble 4 c = true := Nat.ble_eq.mpr (choice_ge h6)
      rw [h5] at h4; cases h4
  · have h4 := Nat.le_of_ble_eq_true h4
    cases h5 : choiceC c
    · exact ⟨(h h5).1, (h h5).2, h2 h4 h5, by simp⟩
    · exact ⟨Nat.zero_le _, Nat.le_of_lt_succ h8, by simp, by simp⟩
theorem base_ok {T ρ a x} (h : choiceC (cls T a) = false → gl T a % 256 ≤ x ∧ x ≤ gl T a / 256 % 256) (h8 : x < 256)
    (he : exactC (cls T a) = true → ρ a = x) (hx : Extra T a x) : (base T a).den ρ x := baseV_ok h h8 he hx
theorem fitsV_ok {ρ : Nat → Nat} {v : V} {a x c g : Nat} (h3 : keptC c = false) (h4 : v.hi ≤ 255) (h5 : fitsV c g v = true)
    (hv : v.den ρ x) : (baseV a c (g % 256) (g / 256 % 256)).den ρ x ∧ ExtraV c g x := by
  have h6 := hv.1; have h7 := hv.2.1
  have hne : exactC c = true → ρ a = x := by
    intro he; simp [keptC, he] at h3
  unfold fitsV at h5
  cases hch : choiceC c
  · simp only [hch, cond, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at h5
    obtain ⟨⟨h8, h9⟩, h10⟩ := h5
    have hr : g % 256 ≤ x ∧ x ≤ g / 256 % 256 := ⟨Nat.le_trans h8 h6, Nat.le_trans h7 h9⟩
    have hx : ExtraV c g x := by
      constructor
      · intro h; rw [hch] at h; cases h
      · intro h5 _
        rcases h10 with h10 | ⟨h10, h11⟩
        · omega
        · rw [hv.eq h10]; exact Nat.eq_of_beq_eq_true h11
    exact ⟨baseV_ok (fun _ => hr) (by omega) hne hx, hx⟩
  · simp only [hch, cond] at h5
    obtain ⟨p, hp, hp'⟩ := List.any_eq_true.1 h5
    simp only [Bool.and_eq_true, Nat.ble_eq] at hp'
    have hx : ExtraV c g x := by
      constructor
      · intro _; exact ⟨p, hp, Nat.le_trans hp'.1 h6, Nat.le_trans h7 hp'.2⟩
      · intro _ h; rw [hch] at h; cases h
    exact ⟨baseV_ok (fun h => by rw [hch] at h; cases h) (by omega) hne hx, hx⟩

section
variable {R T : Nat} {ρ : Nat → Nat} {b : Nat}

theorem look_none {sto a} (h : fresh sto a = true) : look sto a = none := by
  unfold fresh at h
  cases ho : look sto a <;> simp_all

theorem rom_rd {A : AS} {s : S} (hs : Sat R T ρ b A s) {a} (ha : a < 0x4000) : rd s.m a = romb R a := by
  have : isRom a = true := isRom_iff.2 ha
  simp only [rd, this, cond, hs.rom]
theorem ram_rd {m : Mem} {a} (ha : isRam a = true) : rd m a = m.ram a := by
  have h' := isRam_iff.1 ha
  have : isRom a = false := by
    cases hc : isRom a
    · rfl
    · have := isRom_iff.1 hc; omega
  simp only [rd, this, ha, cond]
theorem romb_lt (R a) : romb R a ≤ 255 := by unfold romb; omega
theorem isCell_ram {a} (h : isRam a = true) : isCell a = true := by unfold isCell; rw [h]; rfl
theorem rd_lt {A : AS} {s : S} (hs : Sat R T ρ b A s) (a) : rd s.m a ≤ 255 := by
  simp only [rd]
  cases hc : isRom a
  · cases hr : isRam a
    · have : s.m.io a &&& (255 - offBits a) ≤ 255 - offBits a := Nat.and_le_right
      simp only [cond]; omega
    · have := (hs.cells a (isCell_ram hr)).2; simp only [cond]; omega
  · exact romb_lt _ _

theorem offBits_and (x a) : x &&& (255 - offBits a) &&& offBits a = 0 := by
  unfold offBits
  cases Nat.beq a 0x7D00 <;> cases (Nat.beq a 0x7C00 || Nat.beq a 0x7C80) <;> simp only [cond] <;> rw [Nat.and_assoc] <;> simp

theorem rdA_ok {A : AS} {s : S} (En : Env R T ρ) (hs : Sat R T ρ b A s) {e : Option E} {a a' q : Nat}
    (h1 : a ≤ q) (h2 : q ≤ a') (he : ∀ e', e = some e' → e'.ev ρ = ρ q) : (rdA R T A e a a').den ρ (rd s.m q) := by
  unfold rdA
  cases hab : Nat.beq a a'
  · simp only [cond]
    cases hr : isRom a'
    · simp only
      refine V.den_mk' ?_ ?_
      · cases hj : (Nat.ble (a' - a) 64 && allB isRam a (a' + 1 - a))
        · exact ⟨Nat.zero_le _, rd_lt hs _⟩
        · simp only [Bool.and_eq_true] at hj
          have hr' := allB_ok hj.2 (i := q) (by omega) (by omega)
          have hc := (hs.cells _ (isCell_ram hr')).1
          have := joinB_ok (p := cellV T A.sto) (a := a) (n := a' + 1 - a) (lo := 255) (hi := 0) (i := q) (by omega) (by omega)
          rw [ram_rd hr']
          exact ⟨Nat.le_trans this.1 hc.1, Nat.le_trans hc.2.1 this.2⟩
      · intro e' he'
        cases hp : allB (pure? T A.sto) a (a' + 1 - a)
        · simp [hp] at he'
        · simp only [hp] at he'
          have hp' := allB_ok hp (i := q) (by omega) (by omega)
          simp only [pure?, Bool.and_eq_true] at hp'
          rw [he _ he', ram_rd hp'.1]
          exact (hs.v q hp'.1 hp'.2.2 (look_none hp'.2.1)).symm
    · simp only
      have ha : q < 0x4000 := by have := isRom_iff.1 hr; omega
      refine V.den_mk' ?_ ?_
      · rw [rom_rd hs ha]
        cases hj : Nat.ble (a' - a) 256
        · exact ⟨Nat.zero_le _, romb_lt _ _⟩
        · exact joinB_ok (p := fun b => .k (romb R b)) (by omega) (by omega)
      · intro e' he'; rw [he _ he', rom_rd hs ha, En.rom _ ha]
  · have := Nat.eq_of_beq_eq_true hab
    have hxe : q = a := by omega
    simp only [cond, hxe]
    cases hr : isRom a
    · simp only
      cases hi : isRam a
      · refine ⟨Nat.zero_le _, rd_lt hs _, ?_, by simp⟩
        simp only [rd, hr, hi, cond]
        exact offBits_and _ _
      · simp only; rw [ram_rd hi]; exact (hs.cells _ (isCell_ram hi)).1
    · simp only; rw [rom_rd hs (isRom_iff.1 hr)]; exact V.den_k _ _

theorem mul_le_mul256 {a b c d : Nat} (h : a ≤ b) (g : c ≤ d) : a * 256 + c ≤ b * 256 + d := by omega

theorem rd_ok {A : AS} {s : S} (En : Env R T ρ) (hs : Sat R T ρ b A s) {h l : V} {x y : Nat}
    (hh : h.den ρ x) (hl : l.den ρ y) : (rdV R T A h l).den ρ (rd s.m (x * 256 + y)) := by
  refine rdA_ok En hs (mul_le_mul256 hh.1 hl.1) (mul_le_mul256 hh.2.1 hl.2.1) ?_
  intro e' he
  cases hv : h.e <;> cases hw : l.e <;> simp only [hv, hw, oerd, Option.some.injEq, reduceCtorEq] at he
  subst he; simp only [E.ev, hh.2.2.2 _ hv, hl.2.2.2 _ hw]

/-- a write to the cell `c` (work RAM, video RAM or the mask) outside the stack page -/
theorem Sat.upd {A A' : AS} {s : S} (hs : Sat R T ρ b A s) {c v : Nat} (hc : inStk c = false)
    (hA : A' = { A with sto := A'.sto }) (hv : v < 256) (hcv : (cellV T A'.sto c).den ρ v)
    (hsame : ∀ a, a ≠ c → look A'.sto a = look A.sto a)
    (hex : isRam c = true → keptC (cls T c) = true → look A'.sto c = none → v = ρ c) (hx : Extra T c v) :
    Sat R T ρ b A' { s with m := { s.m with ram := DK.upd s.m.ram c v } } := by
  have hu : ∀ a, a ≠ c → DK.upd s.m.ram c v a = s.m.ram a := by
    intro a ha
    unfold DK.upd
    cases hb : Nat.beq a c
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) ha
  have hu' : DK.upd s.m.ram c v c = v := by simp [DK.upd]
  have hf : A'.f = A.f := by rw [hA]
  have hk : A'.stk = A.stk := by rw [hA]
  have hp : A'.pc = A.pc := by rw [hA]
  have hcs : A.stk = [] ∨ (c < s.sp ∨ s.sp + A.stk.length ≤ c) := by
    by_cases h1 : c < s.sp
    · exact .inr (.inl h1)
    · by_cases h2 : s.sp + A.stk.length ≤ c
      · exact .inr (.inr h2)
      · exfalso
        have h3 := hs.sp; have h4 := hs.len; have h5 := hs.b1; have h6 := hs.b2
        have : inStk c = true := inStk_iff.2 ⟨by omega, by omega⟩
        rw [hc] at this; exact absurd this (by decide)
  constructor
  · exact hs.rom
  · rw [hp]; exact hs.pc
  · rw [hf]; exact hs.f
  · rw [hk]; exact hs.sp
  · rw [hk]; exact hs.len
  · exact hs.b1
  · exact hs.b2
  · intro a h1 h2
    have h5 := hs.b1
    have : a ≠ c := by
      intro h; subst h
      have : inStk a = true := inStk_iff.2 ⟨by omega, h2⟩
      rw [hc] at this; exact absurd this (by decide)
    simp only [hu a this]; exact hs.top a h1 h2
  · rw [hk]
    rcases hcs with h | h
    · rw [h]; trivial
    · exact hs.stk.upd h
  · intro a ha
    by_cases h : a = c
    · subst h; simp only [hu']; exact ⟨hcv, hv⟩
    · simp only [hu a h]
      have := hs.cells a ha
      simp only [cellV, hsame a h] at this ⊢
      exact this
  · intro a ha
    have hac : a ≠ c := by intro h; rw [h, hc] at ha; exact absurd ha (by decide)
    rw [hsame a hac]; exact hs.sto a ha
  · intro a ha hcl hl
    by_cases h : a = c
    · subst h; simp only [hu']; exact hex ha hcl hl
    · simp only [hu a h]; exact hs.v a ha hcl (by rw [← hsame a h]; exact hl)
  · intro a ha
    by_cases h : a = c
    · subst h; simp only [hu']; exact hx
    · simp only [hu a h]; exact hs.ex a ha

theorem fits_ok {v : V} {a x : Nat} (h : fits T v a = true) (hv : v.den ρ x) :
    isRam a = true ∧ inStk a = false ∧ keptC (cls T a) = false ∧ x < 256 ∧ (base T a).den ρ x ∧ Extra T a x := by
  unfold fits at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', Nat.ble_eq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, h3, Nat.lt_succ_of_le (Nat.le_trans hv.2.1 h4), fitsV_ok h3 h4 h5 hv⟩

theorem extra1 {a x : Nat} (h : cls T a = 1) : Extra T a x := by
  unfold Extra; rw [h]; exact ⟨fun h => by simp [choiceC] at h, fun h => by omega⟩
theorem extra0 {a x : Nat} (h : cls T a = 0) : Extra T a x := by
  unfold Extra; rw [h]; exact ⟨fun h => by simp [choiceC] at h, fun h => by omega⟩

theorem wr_ram {m : Mem} {a v : Nat} (ha : isRam a = true) : wr m a v = { m with ram := DK.upd m.ram a v } := by
  simp only [wr, ha, cond]

theorem rom_not_ram {a : Nat} (h : a < 0x4000) : isRam a = false ∧ Nat.beq a 0x7D84 = false := by
  constructor
  · cases hr : isRam a
    · rfl
    · have := isRam_iff.1 hr; omega
  · cases hb : Nat.beq a 0x7D84
    · rfl
    · have := Nat.eq_of_beq_eq_true hb; omega
theorem wr_rom {m : Mem} {a v : Nat} (h : a < 0x4000) : wr m a v = m := by
  have := rom_not_ram h
  simp only [wr, this.1, this.2, cond]

theorem wrA_ok {A A' : AS} {s : S} (hs : Sat R T ρ b A s) {v : V} {a a' q x : Nat}
    (h1 : a ≤ q) (h2 : q ≤ a') (hv : v.den ρ x) (h : wrA T A v a a' = some A') :
    Sat R T ρ b A' { s with m := wr s.m q x } := by
  have shared : ∀ c, fits T v c = true → fresh A.sto c = true → Sat R T ρ b A { s with m := wr s.m c x } := by
    intro c hf hn
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := fits_ok hf hv
    rw [wr_ram g1]
    refine hs.upd g2 rfl g4 ?_ (fun _ _ => rfl) (fun _ h => by rw [g3] at h; cases h) g6
    simp only [cellV, look_none hn]; exact g5
  unfold wrA at h
  cases hab : Nat.beq a a'
  · simp only [hab, cond] at h
    cases hlt : Nat.blt a' 0x4000
    case true =>
      simp only [hlt, Option.some.injEq] at h
      subst h
      have hq : q < 0x4000 := Nat.lt_of_le_of_lt h2 (by simpa only [Nat.blt_eq] using hlt)
      rw [wr_rom hq]; exact hs
    simp only [hlt] at h
    cases hp : allB (fun b => fits T v b && fresh A.sto b) a (a' + 1 - a)
    · simp [hp] at h
    · simp only [hp, Option.some.injEq] at h
      subst h
      have := allB_ok hp (i := q) (by omega) (by omega)
      simp only [Bool.and_eq_true] at this
      exact shared q this.1 this.2
  · have := Nat.eq_of_beq_eq_true hab
    have hq : q = a := by omega
    subst hq
    simp only [hab, cond] at h
    cases hr : isRam q
    · simp only [hr] at h
      cases hm : Nat.beq q 0x7D84
      · simp only [hm, Option.some.injEq] at h
        subst h
        have : wr s.m q x = s.m := by simp only [wr, hr, hm, cond]
        rw [this]; exact hs
      · simp only [hm] at h
        cases hc : Nat.beq (cls T maskCell) 1
        · simp [hc] at h
        · simp only [hc, Option.some.injEq] at h
          have : wr s.m q x = { s.m with ram := DK.upd s.m.ram maskCell (x &&& 1) } := by simp only [wr, hr, hm, cond]
          rw [this]
          subst h
          have hx1 : x &&& 1 ≤ 1 := Nat.and_le_right
          refine hs.upd (by decide) rfl (by omega) ?_ ?_ ?_ (extra1 (Nat.eq_of_beq_eq_true hc))
          · simp only [cellV, look_put, ite_true]; exact a2_ok (o := .and) hv (V.den_k _ _)
          · intro a ha; simp only [look_put, ha, ite_false]
          · intro h; exact absurd h (by decide)
    · simp only [hr] at h
      cases hc : (!inStk q && (Nat.beq (cls T q) 1 && Nat.ble v.hi 255))
      · simp only [hc] at h
        cases hf : (fits T v q && fresh A.sto q)
        · simp [hf] at h
        · simp only [hf, Option.some.injEq] at h
          subst h
          simp only [Bool.and_eq_true] at hf
          exact shared q hf.1 hf.2
      · simp only [hc, Option.some.injEq] at h
        simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at hc
        have hx := hv.2.1
        rw [wr_ram hr]
        subst h
        refine hs.upd hc.1 rfl (by omega) ?_ ?_ ?_ (extra1 (Nat.eq_of_beq_eq_true hc.2.1))
        · simp only [cellV, look_put, ite_true]; exact hv
        · intro a ha; simp only [look_put, ha, ite_false]
        · intro _ _ h; simp [look_put] at h

theorem Sat.put {A : AS} {s : S} (hs : Sat R T ρ b A s) {v : V} {x : Nat} (q : DK.R) (hv : v.den ρ x) :
    Sat R T ρ b { A with f := A.f.put v q } { s with f := s.f.put x q } := by
  refine { hs with f := ?_ }
  intro r
  simp only [File.get_put]
  split
  · exact hv
  · exact hs.f r

theorem Sat.pop {A : AS} {s : S} (hs : Sat R T ρ b A s) {v : V} {l : List V} (h : A.stk = v :: l) :
    Sat R T ρ b { A with stk := l } { s with sp := w16 (s.sp + 1) } ∧ v.den ρ (rd s.m s.sp) := by
  have h1 := hs.sp; have h2 := hs.len; have h3 := hs.b1; have h4 := hs.b2; have h5 := hs.stk
  rw [h] at h1 h2 h5
  simp only [List.length_cons] at h1 h2
  have hw : w16 (s.sp + 1) = s.sp + 1 := by unfold w16; omega
  refine ⟨{ hs with sp := ?_, len := ?_, stk := ?_ }, ?_⟩
  · simp only [hw]; omega
  · simp only; omega
  · simp only [hw]; exact h5.2
  · rw [ram_rd (isRam_iff.2 (.inl ⟨by omega, by omega⟩))]; exact h5.1

theorem Sat.push {A : AS} {s : S} (En : Env R T ρ) (hs : Sat R T ρ b A s) {v : V} {x : Nat} (hv : v.den ρ x)
    (hx : v.hi ≤ 255) (hl : A.stk.length < 0x80) :
    Sat R T ρ b { A with stk := v :: A.stk } { s with sp := w16 (s.sp + 65535), m := wr s.m (w16 (s.sp + 65535)) x } := by
  have h1 := hs.sp; have h3 := hs.b1; have h4 := hs.b2
  have hw : w16 (s.sp + 65535) = s.sp - 1 := by unfold w16; omega
  have hr : isRam (s.sp - 1) = true := isRam_iff.2 (.inl ⟨by omega, by omega⟩)
  have hk : inStk (s.sp - 1) = true := inStk_iff.2 ⟨by omega, by omega⟩
  have hx' := hv.2.1
  have hu : ∀ a, a ≠ s.sp - 1 → DK.upd s.m.ram (s.sp - 1) x a = s.m.ram a := by
    intro a ha
    unfold DK.upd
    cases hb : Nat.beq a (s.sp - 1)
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) ha
  have hu' : DK.upd s.m.ram (s.sp - 1) x (s.sp - 1) = x := by simp [DK.upd]
  have hg := En.stk _ hk
  have hc0 : cls T (s.sp - 1) = 0 := by unfold cls; rw [hg]
  rw [hw, wr_ram hr]
  constructor
  · exact hs.rom
  · exact hs.pc
  · exact hs.f
  · simp only [List.length_cons]; omega
  · simp only [List.length_cons]; omega
  · exact h3
  · exact h4
  · intro a h5 h6
    simp only [hu a (by omega)]; exact hs.top a h5 h6
  · refine ⟨?_, ?_⟩
    · simp only [hu']; exact hv
    · have : s.sp - 1 + 1 = s.sp := by omega
      simp only [this]; exact hs.stk.upd (.inl (by omega))
  · intro a ha
    by_cases h : a = s.sp - 1
    · subst h
      simp only [hu']
      refine ⟨?_, by omega⟩
      simp only [cellV, hs.sto _ hk]
      refine base_ok ?_ (by omega) (fun h => by rw [hc0] at h; cases h) (extra0 hc0)
      intro _; rw [hg]; exact ⟨by omega, by omega⟩
    · simp only [hu a h]; exact hs.cells a ha
  · exact hs.sto
  · intro a ha hcl hlk
    by_cases h : a = s.sp - 1
    · subst h; rw [hc0] at hcl; cases hcl
    · simp only [hu a h]; exact hs.v a ha hcl hlk
  · intro a ha
    by_cases h : a = s.sp - 1
    · subst h; exact extra0 hc0
    · simp only [hu a h]; exact hs.ex a ha

def allC (ρ : Nat → Nat) (cs : List C) : Prop := ∀ c ∈ cs, c.ok ρ
theorem addCond_ok {cs : List C} {v : V} {x : Nat} (h : allC ρ cs) (hv : v.den ρ x) {lo hi : Nat} (h1 : lo ≤ x) (h2 : x ≤ hi) :
    allC ρ (addCond cs v lo hi) := by
  unfold addCond
  cases he : v.e with
  | none => exact h
  | some e =>
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · have := hv.2.2.2 _ he
      exact ⟨by simp only [this]; exact h1, by simp only [this]; exact h2⟩
    · exact h c hc

theorem aU_ok (En : Env R T ρ) : ∀ (us : List U) {A : AS} {s : S} {cs : List C} {l : List (List C × AS)},
    Sat R T ρ b A s → allC ρ cs → aU R T us A cs = some l → ∃ r ∈ l, allC ρ r.1 ∧ Sat R T ρ b r.2 (runU us s) := by
  intro us
  induction us with
  | nil =>
    intro A s cs l hs hc h
    simp only [aU, Option.some.injEq] at h
    subst h
    exact ⟨_, List.mem_singleton.2 rfl, hc, hs⟩
  | cons u us ih =>
    intro A s cs l hs hc h
    cases u with
    | set q x => exact ih (hs.put q (X.av_ok hs.f x)) hc h
    | ld q hh ll =>
      have h1 := X.av_ok hs.f hh; have h2 := X.av_ok hs.f ll
      simp only [aU] at h
      cases hb : (Nat.beq (hh.av A.f).lo (hh.av A.f).hi && (Nat.beq (ll.av A.f).lo (ll.av A.f).hi &&
          codeC T A.sto ((hh.av A.f).lo * 256 + (ll.av A.f).lo)))
      · simp only [hb, cond] at h
        exact ih (hs.put q (rd_ok En hs h1 h2)) hc h
      · simp only [hb, cond] at h
        simp only [Bool.and_eq_true] at hb
        obtain ⟨hb1, hb2, hb3⟩ := hb
        simp only [codeC, Bool.and_eq_true] at hb3
        rw [← h1.eq hb1, ← h2.eq hb2] at h hb3
        obtain ⟨p, hp, hp1, hp2⟩ := (hs.ex _ (isCell_ram hb3.1)).1 hb3.2.1
        obtain ⟨la, ha, hla⟩ := catO_ok h hp
        obtain ⟨r, hr1, hr2⟩ := ih (hs.put q (x := rd s.m (hh.ev s.f * 256 + ll.ev s.f)) (V.den_mk' (by rw [ram_rd hb3.1]; exact ⟨hp1, hp2⟩) (by simp))) hc ha
        exact ⟨r, hla _ hr1, hr2⟩
    | st hh ll v =>
      simp only [aU] at h
      cases hw : wrV T A (hh.av A.f) (ll.av A.f) (v.av A.f) with
      | none => simp [hw] at h
      | some A' =>
        simp only [hw] at h
        have h1 := X.av_ok hs.f hh; have h2 := X.av_ok hs.f ll
        exact ih (wrA_ok hs (mul_le_mul256 h1.1 h2.1) (mul_le_mul256 h1.2.1 h2.2.1) (X.av_ok hs.f v) hw) hc h
    | push x =>
      simp only [aU] at h
      cases hb : (Nat.ble (x.av A.f).hi 255 && Nat.blt A.stk.length 0x80)
      · simp [hb] at h
      · simp only [hb, cond] at h
        simp only [Bool.and_eq_true, Nat.ble_eq] at hb
        exact ih (hs.push En (X.av_ok hs.f x) hb.1 (blt_iff.1 hb.2)) hc h
    | pop q =>
      simp only [aU] at h
      cases hk : A.stk with
      | nil => simp [hk] at h
      | cons v l' =>
        simp only [hk] at h
        have := hs.pop hk
        exact ih (this.1.put q this.2) hc h
    | incsp =>
      simp only [aU] at h
      cases hk : A.stk with
      | nil => simp [hk] at h
      | cons v l' =>
        simp only [hk] at h
        exact ih (hs.pop hk).1 hc h
    | setsp n => simp [aU] at h
    | xy => exact ih (hs.put .xf ⟨Nat.zero_le _, Nat.and_le_right, by simp, by simp⟩) hc h
    | when x =>
      have hv := X.av_ok hs.f x
      simp only [aU] at h
      simp only [runU]
      cases h0 : Nat.beq (x.av A.f).hi 0
      · simp only [h0, cond] at h
        cases h1 : Nat.ble (x.av A.f).hi 1
        · simp [h1] at h
        · simp only [h1] at h
          have h1' := Nat.le_of_ble_eq_true h1
          have hle := hv.2.1
          cases h2 : Nat.beq (x.av A.f).lo 1
          · simp only [h2] at h
            cases h3 : aU R T us A (addCond cs (x.av A.f) 1 1) with
            | none => simp [h3] at h
            | some l' =>
              simp only [h3, Option.some.injEq] at h
              subst h
              cases hx : Nat.beq (x.ev s.f) 1
              · have : x.ev s.f = 0 := by have := Nat.ne_of_beq_eq_false hx; omega
                exact ⟨_, List.mem_cons_self, addCond_ok hc hv (by omega) (by omega), hs⟩
              · have : x.ev s.f = 1 := Nat.eq_of_beq_eq_true hx
                obtain ⟨r, hr, hr'⟩ := ih hs (addCond_ok hc hv (lo := 1) (hi := 1) (by omega) (by omega)) h3
                exact ⟨r, List.mem_cons_of_mem _ hr, hr'⟩
          · simp only [h2] at h
            have h2' := Nat.eq_of_beq_eq_true h2
            have := hv.1
            have hx : Nat.beq (x.ev s.f) 1 = true := by
              have : x.ev s.f = 1 := by omega
              rw [this]; rfl
            simp only [hx, cond]; exact ih hs hc h
      · simp only [h0, cond, Option.some.injEq] at h
        have := Nat.eq_of_beq_eq_true h0
        have hle := hv.2.1
        have hx : x.ev s.f = 0 := by omega
        subst h
        rw [hx]
        exact ⟨_, List.mem_singleton.2 rfl, hc, hs⟩
    | goto n => exact ih (A := { A with pc := n }) { hs with pc := rfl } hc h
    | jump hh ll =>
      simp only [aU] at h
      cases hb : (Nat.beq (hh.av A.f).lo (hh.av A.f).hi && Nat.beq (ll.av A.f).lo (ll.av A.f).hi)
      · simp [hb] at h
      · simp only [hb, cond] at h
        simp only [Bool.and_eq_true] at hb
        refine ih (A := { A with pc := (hh.av A.f).lo * 256 + (ll.av A.f).lo }) { hs with pc := ?_ } hc h
        simp only [(X.av_ok hs.f hh).eq hb.1, (X.av_ok hs.f ll).eq hb.2]

/-- what the outside world answers is not part of the symbolic state -/
theorem Sat.fetch {A : AS} {s : S} (hs : Sat R T ρ b A s) (n : Nat) (io : Nat → Nat) (x : Nat) :
    Sat R T ρ b { A with pc := n } { s with pc := n, m := { s.m with io := io, x := x } } :=
  { hs with pc := rfl }

/-- the scratch registers have no meaning between two instructions -/
def dropV (v : V) : V := bif Nat.ble v.hi 255 then .top else v
def dropTU (A : AS) : AS := { A with f := { A.f with t := dropV A.f.t, u := dropV A.f.u } }
theorem dropV_ok {v : V} {x : Nat} (h : v.den ρ x) : (dropV v).den ρ x := by
  unfold dropV
  cases hb : Nat.ble v.hi 255
  · exact h
  · exact ⟨Nat.zero_le _, Nat.le_trans h.2.1 (Nat.le_of_ble_eq_true hb), by simp [V.top], fun e he => by cases he⟩
theorem dropTU_ok {A : AS} {s : S} (hs : Sat R T ρ b A s) : Sat R T ρ b (dropTU A) s := by
  refine { hs with f := ?_ }
  intro q
  have h := hs.f q
  cases q <;> first | exact h | exact dropV_ok h
/-- One symbolic instruction. -/
def astep (R T : Nat) (A : AS) : Option (List (List C × AS)) :=
  bif Nat.blt A.pc 0x3FFC then
    match code (romb R) A.pc with
    | some r => match aU R T r.1 { A with pc := r.2 } [] with
      | some l => some (l.map fun r => (r.1, dropTU r.2))
      | none => none
    | none => none
  else none

/-- Every machine step from a state described by `A`, other than an interrupt, ends in one of the results. -/
theorem astep_ok (En : Env R T ρ) {A : AS} {s s' : S} {l : List (List C × AS)} (hs : Sat R T ρ b A s)
    (h : astep R T A = some l) (hn : Next s s') :
    (∃ r ∈ l, allC ρ r.1 ∧ Sat R T ρ b r.2 s') ∨ (s.m.ram maskCell = 1 ∧ quiet s.pc = false ∧ s' = nmi s) := by
  unfold astep at h
  cases hp : Nat.blt A.pc 0x3FFC
  · simp [hp] at h
  · simp only [hp, cond] at h
    have hp' := blt_iff.1 hp
    cases hcd : code (romb R) A.pc with
    | none => simp [hcd] at h
    | some r =>
      simp only [hcd] at h
      cases hn with
      | instr io x us nx h1 h2 =>
        rw [hs.rom, hs.pc, hcd] at h2
        simp only [Option.some.injEq] at h2
        subst h2
        split at h
        case h_2 => cases h
        rename_i l' hl'
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨r, hr, hc, hs'⟩ := aU_ok En us (hs.fetch nx io x) (by intro c hc; cases hc) hl'
        exact .inl ⟨_, List.mem_map.2 ⟨r, hr, rfl⟩, hc, dropTU_ok hs'⟩
      | nmi h1 h2 => exact .inr ⟨h1, h2, rfl⟩
      | wild _ h1 =>
        rw [hs.rom, hs.pc, hcd] at h1
        rcases h1 with h1 | h1
        · omega
        · cases h1
end

end DK
