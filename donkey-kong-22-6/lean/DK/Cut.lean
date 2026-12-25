import DK.Exact
/-!
# Joining exact pieces, registers included

Between two pieces the knowledge about the memory is carried by `Know`.  Registers are carried the same way: at a cut, register number `i` gets the name
`0x10014 + i`, next to the names 0x10000..0x10013 of what the interrupt has saved.
-/
namespace DK
def regB : Nat := 0x10014

/-- the expression does not use the names of registers at a cut -/
def E.lo : E → Bool
  | .k _ => true
  | .v a => Nat.blt a 0x10014
  | .rd _ _ => false
  | .o1 _ x => x.lo
  | .o2 _ x y => x.lo && y.lo
  | .o3 _ x y z => x.lo && (y.lo && z.lo)
def V.lowE (v : V) : Bool := match v.e with | some e => e.lo | none => true
def Agree (ρ ρ' : Nat → Nat) : Prop := ∀ a, a < 0x10014 → ρ' a = ρ a
theorem E.lo_ev {ρ ρ' : Nat → Nat} (hg : Agree ρ ρ') : ∀ {e : E}, e.lo = true → e.ev ρ' = e.ev ρ := by
  intro e
  induction e with
  | k n => intro _; rfl
  | v a => intro h; exact hg a (blt_iff.1 h)
  | rd _ _ => intro h; cases h
  | o1 o x ih => intro h; simp only [E.lo] at h; simp only [E.ev, ih h]
  | o2 o x y ih ih' => intro h; simp only [E.lo, Bool.and_eq_true] at h; simp only [E.ev, ih h.1, ih' h.2]
  | o3 o x y z ih ih' ih'' => intro h; simp only [E.lo, Bool.and_eq_true] at h; simp only [E.ev, ih h.1, ih' h.2.1, ih'' h.2.2]
theorem V.lo_den {ρ ρ' : Nat → Nat} (hg : Agree ρ ρ') {v : V} {x : Nat} (h : v.lowE = true) (hv : v.den ρ x) : v.den ρ' x := by
  refine ⟨hv.1, hv.2.1, hv.2.2.1, fun e he => ?_⟩
  unfold V.lowE at h; rw [he] at h
  rw [E.lo_ev hg h]; exact hv.2.2.2 e he
theorem SatStk.lo {ρ ρ' ram : Nat → Nat} (hg : Agree ρ ρ') : ∀ {l sp}, l.all V.lowE = true → SatStk ρ ram sp l → SatStk ρ' ram sp l
  | [], _, _, _ => trivial
  | v :: l, sp, h, hs => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact ⟨V.lo_den hg h.1 hs.1, SatStk.lo hg h.2 hs.2⟩
theorem cell_lt {a : Nat} (h : isCell a = true) : a < 0x10014 := by
  simp only [isCell, Bool.or_eq_true] at h
  rcases h with h | h
  · have := isRam_iff.1 h; omega
  · have := Nat.eq_of_beq_eq_true h; unfold maskCell at this; omega
theorem baseV_lo {a c l h : Nat} (ha : a < 0x10014) : (baseV a c l h).lowE = true := by
  unfold baseV
  cases Nat.ble 4 c
  · simp only [cond]
    unfold V.mk'
    cases Nat.beq l h
    · cases exactC c
      · rfl
      · exact blt_iff.2 ha
    · rfl
  · cases choiceC c <;> rfl

/-- the names from 0x10014 on may be given a new meaning, if only the registers use them -/
theorem Sat.ren {R T : Nat} {ρ ρ' : Nat → Nat} {b : Nat} {A : AS} {s : S} (hs : Sat R T ρ b A s) (hg : Agree ρ ρ')
    (h1 : A.stk.all V.lowE = true) (h2 : (A.sto.all fun p => p.2.lowE) = true) {f : File V} (hf : ∀ q, (f.get q).den ρ' (s.f.get q)) :
    Sat R T ρ' b { A with f := f } s := by
  have hb2 := hs.b2
  refine { rom := hs.rom, pc := hs.pc, f := hf, sp := hs.sp, len := hs.len, b1 := hs.b1, b2 := hs.b2, top := ?_, stk := hs.stk.lo hg h1, cells := ?_, sto := hs.sto, v := ?_, ex := hs.ex }
  · intro a h h'; rw [hs.top a h h']; exact (hg a (by omega)).symm
  · intro a ha
    refine ⟨V.lo_den hg ?_ (hs.cells a ha).1, (hs.cells a ha).2⟩
    show (cellV T A.sto a).lowE = true
    unfold cellV
    cases hl : look A.sto a with
    | none => exact baseV_lo (cell_lt ha)
    | some v => exact List.all_eq_true.1 h2 _ (look_mem hl)
  · intro a ha hk hl; rw [hs.v a ha hk hl]; exact (hg a (cell_lt (cell_of_ram ha))).symm

def tg (i : Nat) (v : V) : V := { v with e := some (.v (0x10014 + i)) }
/-- the eleven byte registers with their names -/
def tagF (f : File V) : File V := { f with a := tg 0 f.a, b := tg 1 f.b, c := tg 2 f.c, d := tg 3 f.d, e := tg 4 f.e, h := tg 5 f.h, l := tg 6 f.l, xh := tg 7 f.xh, xl := tg 8 f.xl, yh := tg 9 f.yh, yl := tg 10 f.yl }
def AS.tag (A : AS) : AS := { A with f := tagF A.f }
def tagρ (ρ : Nat → Nat) (f : File Nat) (a : Nat) : Nat := bif Nat.blt a 0x10014 then ρ a else regVal f (a - 0x10014)
theorem tagρ_agree (ρ f) : Agree ρ (tagρ ρ f) := by intro a ha; unfold tagρ; rw [blt_iff.2 ha]; rfl
theorem tagρ_reg (ρ f) {i : Nat} : tagρ ρ f (0x10014 + i) = regVal f i := by
  unfold tagρ
  rw [blt_f (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; rfl
theorem noE_den {ρ ρ' : Nat → Nat} {v : V} {x : Nat} (h : noE v = true) (hv : v.den ρ x) : v.den ρ' x := by
  refine ⟨hv.1, hv.2.1, hv.2.2.1, fun e he => ?_⟩
  unfold noE at h; rw [he] at h; cases h
theorem tg_den {ρ ρ' : Nat → Nat} {v : V} {x i : Nat} (hv : v.den ρ x) (h : ρ' (0x10014 + i) = x) : (tg i v).den ρ' x := by
  refine ⟨hv.1, hv.2.1, hv.2.2.1, fun e he => ?_⟩
  simp only [tg, Option.some.injEq] at he
  subst he; exact h

/-- give the registers their names -/
theorem Sat.tag {R T : Nat} {ρ : Nat → Nat} {b : Nat} {A : AS} {s : S} (hs : Sat R T ρ b A s)
    (h1 : A.stk.all V.lowE = true) (h2 : (A.sto.all fun p => p.2.lowE) = true) (h3 : allF noE A.f = true) : Sat R T (tagρ ρ s.f) b A.tag s := by
  refine hs.ren (tagρ_agree _ _) h1 h2 fun q => ?_
  have hq := hs.f q
  have hn := allF_ok h3 q
  cases q
  case a => exact tg_den hq (tagρ_reg ρ s.f (i := 0))
  case b => exact tg_den hq (tagρ_reg ρ s.f (i := 1))
  case c => exact tg_den hq (tagρ_reg ρ s.f (i := 2))
  case d => exact tg_den hq (tagρ_reg ρ s.f (i := 3))
  case e => exact tg_den hq (tagρ_reg ρ s.f (i := 4))
  case h => exact tg_den hq (tagρ_reg ρ s.f (i := 5))
  case l => exact tg_den hq (tagρ_reg ρ s.f (i := 6))
  case xh => exact tg_den hq (tagρ_reg ρ s.f (i := 7))
  case xl => exact tg_den hq (tagρ_reg ρ s.f (i := 8))
  case yh => exact tg_den hq (tagρ_reg ρ s.f (i := 9))
  case yl => exact tg_den hq (tagρ_reg ρ s.f (i := 10))
  all_goals exact noE_den hn hq

/-- what is known about register number `i` -/
def regA (K : Know) (f : File V) : Nat → Option KV
  | 0 => f.a.at K | 1 => f.b.at K | 2 => f.c.at K | 3 => f.d.at K | 4 => f.e.at K | 5 => f.h.at K | 6 => f.l.at K
  | 7 => f.xh.at K | 8 => f.xl.at K | 9 => f.yh.at K | 10 => f.yl.at K | _ => none
/-- what is known at a leaf, for the next piece: cells and registers -/
def nextG (B T : Nat) (K : Know) (A : AS) : Know := fun a =>
  bif Nat.blt a 0x4000 then K a else bif Nat.blt a B then nextK T K A a else regA K A.f (a - B)
def nextA (T : Nat) (K : Know) (A : AS) : Know := nextG 0x10014 T K A
theorem nextA_ok {R T : Nat} {ρ : Nat → Nat} {b : Nat} (En : Env R T ρ) {K : Know} {r0 : Nat → Nat} (h : K.ok r0 ρ) {A : AS} {s : S} (hs : Sat R T ρ b A s) :
    (nextA T K A).ok r0 (tagρ (reb R ρ s.m.ram) s.f) := by
  intro a n hn
  unfold nextA nextG at hn
  cases h1 : Nat.blt a 0x4000
  · simp only [h1, cond] at hn
    cases h2 : Nat.blt a 0x10014
    · simp only [h2] at hn
      have ha : 0x10014 ≤ a := Nat.le_of_not_lt fun h => by rw [blt_iff.2 h] at h2; cases h2
      obtain ⟨i, rfl⟩ : ∃ i, a = 0x10014 + i := ⟨a - 0x10014, by omega⟩
      rw [tagρ_reg]
      rw [Nat.add_sub_cancel_left] at hn
      unfold regA at hn
      split at hn
      · exact V.at_ok h (hs.f .a) hn
      · exact V.at_ok h (hs.f .b) hn
      · exact V.at_ok h (hs.f .c) hn
      · exact V.at_ok h (hs.f .d) hn
      · exact V.at_ok h (hs.f .e) hn
      · exact V.at_ok h (hs.f .h) hn
      · exact V.at_ok h (hs.f .l) hn
      · exact V.at_ok h (hs.f .xh) hn
      · exact V.at_ok h (hs.f .xl) hn
      · exact V.at_ok h (hs.f .yh) hn
      · exact V.at_ok h (hs.f .yl) hn
      · cases hn
    · simp only [h2] at hn
      have hr := (nextC_some hn).1
      have h3 := isRam_iff.1 hr
      rw [tagρ_agree _ _ a (by omega), reb_ram (by omega) (by omega)]
      exact nextK_ok h hs a n hn
  · simp only [h1, cond] at hn
    have ha := blt_iff.1 h1
    rw [tagρ_agree _ _ a (by omega), reb_rom ha, ← En.rom a ha]
    exact h a n hn
end DK

namespace DK
/-! ### Chains of exact pieces -/
/-- what the interrupt has saved is known, and the stack of the interrupted code is untouched -/
def Fr2 (R b : Nat) (s0 : S) (ρ : Nat → Nat) : Prop := (∀ a, 0x10000 ≤ a → a < 0x10014 → ρ a = snap R s0 a) ∧ ∀ a, b ≤ a → a < 0x6C00 → ρ a = s0.m.ram a
theorem Fr2.next {R T b s0 ρ A s} (h : Fr2 R b s0 ρ) (hs : Sat R T ρ b A s) (f : File Nat) : Fr2 R b s0 (tagρ (reb R ρ s.m.ram) f) := by
  have hb1 := hs.b1
  refine ⟨fun a ha ha' => ?_, fun a h1 h2 => ?_⟩
  · rw [tagρ_agree _ _ a ha', reb_gh ha]; exact h.1 a ha ha'
  · rw [tagρ_agree _ _ a (by omega), reb_ram (by omega) (by omega), hs.top a h1 h2]; exact h.2 a h1 h2
theorem Env.tag {R T ρ} (h : Env R T ρ) (f : File Nat) : Env R T (tagρ ρ f) := ⟨fun a ha => by rw [tagρ_agree _ _ a (by omega)]; exact h.rom a ha, h.stk⟩

/-! A leaf may leave a value that the start of the next piece admits only because of what is known (for instance x ≥ 8).  `clip` cuts the ranges down to
those of the next start; `okV` checks that this loses nothing: the range was inside before, or the value is known and lies inside. -/
def clipV (v : V) (l h z : Nat) : V := ⟨bif Nat.ble l v.lo then v.lo else l, bif Nat.ble v.hi h then v.hi else h, v.z ||| z, v.e⟩
def okV (K : Know) (v : V) (l h z : Nat) : Bool :=
  (Nat.ble l v.lo && (Nat.ble v.hi h && Nat.beq z 0)) || match v.at K with | some (.n n) => Nat.ble l n && (Nat.ble n h && Nat.beq (n &&& z) 0) | _ => false
theorem clipV_den {K : Know} {r0 ρ : Nat → Nat} (hK : K.ok r0 ρ) {v : V} {l h z x : Nat} (hc : okV K v l h z = true) (hv : v.den ρ x) :
    (clipV v l h z).den ρ x := by
  have key : l ≤ x ∧ x ≤ h ∧ x &&& z = 0 := by
    unfold okV at hc
    rw [Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · simp only [Bool.and_eq_true, Nat.ble_eq] at hc
      have hz := Nat.eq_of_beq_eq_true hc.2.2
      exact ⟨Nat.le_trans hc.1 hv.1, Nat.le_trans hv.2.1 hc.2.1, by rw [hz]; exact Nat.and_zero x⟩
    · split at hc
      · rename_i n hn
        have hx : x = n := V.at_ok hK hv hn
        simp only [Bool.and_eq_true, Nat.ble_eq] at hc
        rw [hx]; exact ⟨hc.1, hc.2.1, Nat.eq_of_beq_eq_true hc.2.2⟩
      · cases hc
  refine ⟨?_, ?_, ?_, hv.2.2.2⟩
  · show (bif Nat.ble l v.lo then v.lo else l) ≤ x
    cases Nat.ble l v.lo
    · exact key.1
    · exact hv.1
  · show x ≤ (bif Nat.ble v.hi h then v.hi else h)
    cases Nat.ble v.hi h
    · exact key.2.1
    · exact hv.2.1
  · show x &&& (v.z ||| z) = 0
    rw [Nat.and_or_distrib_left, hv.2.2.1, key.2.2]; rfl

def map2F (g : V → V → V) (f f' : File V) : File V := { f with
  a := g f.a f'.a, b := g f.b f'.b, c := g f.c f'.c, d := g f.d f'.d, e := g f.e f'.e, h := g f.h f'.h, l := g f.l f'.l, xh := g f.xh f'.xh, xl := g f.xl f'.xl, yh := g f.yh f'.yh, yl := g f.yl f'.yl }
def all2F (g : V → V → Bool) (f f' : File V) : Bool := g f.a f'.a && (g f.b f'.b && (g f.c f'.c && (g f.d f'.d && (g f.e f'.e && (g f.h f'.h && (g f.l f'.l &&
  (g f.xh f'.xh && (g f.xl f'.xl && (g f.yh f'.yh && g f.yl f'.yl)))))))))
/-- the range that the next piece (table `T'`, cells `l'`) admits for the cell `a`; `none`: nothing to cut -/
def rngC (T' : Nat) (l' : Sto) (a : Nat) : Option (Nat × Nat) := match look l' a with
  | some _ => none | none => bif Nat.ble (cls T' a) 3 then some (gl T' a % 256, gl T' a / 256 % 256) else none
def cutR (v : V) : Option (Nat × Nat) → V | some r => clipV v r.1 r.2 0 | none => v
def okR (K : Know) (v : V) : Option (Nat × Nat) → Bool | some r => okV K v r.1 r.2 0 | none => true
theorem cutR_den {K : Know} {r0 ρ : Nat → Nat} (hK : K.ok r0 ρ) {v : V} {x : Nat} : ∀ {r}, okR K v r = true → v.den ρ x → (cutR v r).den ρ x
  | some _, h, hv => clipV_den hK h hv
  | none, _, hv => hv
def clipC (T' : Nat) (l' : Sto) (p : Nat × V) : Nat × V := (p.1, cutR p.2 (rngC T' l' p.1))
def okC (T' : Nat) (l' : Sto) (K : Know) (p : Nat × V) : Bool := okR K p.2 (rngC T' l' p.1)
def AS.clip (A : AS) (T' : Nat) (B : AS) : AS := { A with f := map2F (fun v w => clipV v w.lo w.hi w.z) A.f B.f, sto := A.sto.map (clipC T' B.sto) }
def dynOk (T' : Nat) (B : AS) (K : Know) (A : AS) : Bool := all2F (fun v w => okV K v w.lo w.hi w.z) A.f B.f && A.sto.all (okC T' B.sto K)

theorem look_clip (T' : Nat) (l' : Sto) (a : Nat) : ∀ l : Sto, look (l.map (clipC T' l')) a = (look l a).map fun v => cutR v (rngC T' l' a)
  | [] => rfl
  | (b, v) :: l => by
    show look ((b, cutR v (rngC T' l' b)) :: l.map (clipC T' l')) a = _
    unfold look
    cases hb : Nat.beq a b
    · exact look_clip T' l' a l
    · have := Nat.eq_of_beq_eq_true hb
      subst this; rfl

theorem Sat.clip {R T T' : Nat} {ρ r0 : Nat → Nat} {b : Nat} {A B : AS} {s : S} {K : Know} (hK : K.ok r0 ρ) (hs : Sat R T ρ b A s) (h : dynOk T' B K A = true) :
    Sat R T ρ b (A.clip T' B) s := by
  simp only [dynOk, all2F, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, hc⟩ := h
  have hl := look_clip T' B.sto
  refine { rom := hs.rom, pc := hs.pc, f := fun q => ?_, sp := hs.sp, len := hs.len, b1 := hs.b1, b2 := hs.b2, top := hs.top, stk := hs.stk, cells := ?_, sto := ?_, v := ?_, ex := hs.ex }
  · have hq := hs.f q
    cases q
    case a => exact clipV_den hK h1 hq
    case b => exact clipV_den hK h2 hq
    case c => exact clipV_den hK h3 hq
    case d => exact clipV_den hK h4 hq
    case e => exact clipV_den hK h5 hq
    case h => exact clipV_den hK h6 hq
    case l => exact clipV_den hK h7 hq
    case xh => exact clipV_den hK h8 hq
    case xl => exact clipV_den hK h9 hq
    case yh => exact clipV_den hK h10 hq
    case yl => exact clipV_den hK h11 hq
    all_goals exact hq
  · intro a ha
    refine ⟨?_, (hs.cells a ha).2⟩
    have hv := (hs.cells a ha).1
    unfold cellV at hv ⊢
    show (match look (A.sto.map (clipC T' B.sto)) a with | some v => v | none => base T a).den ρ _
    rw [hl]
    cases hk : look A.sto a with
    | none => rw [hk] at hv; exact hv
    | some v =>
      rw [hk] at hv
      exact cutR_den hK (List.all_eq_true.1 hc _ (look_mem hk)) hv
  · intro a ha
    show look (A.sto.map (clipC T' B.sto)) a = none
    rw [hl, hs.sto a ha]; rfl
  · intro a ha hk hn
    refine hs.v a ha hk ?_
    have : look (A.sto.map (clipC T' B.sto)) a = none := hn
    rw [hl] at this
    cases h : look A.sto a with
    | none => rfl
    | some v => rw [h] at this; cases this

/-- one piece: its start, how it is executed, and the tree of all its cases -/
structure Piece where
  A : AS
  d : Drive
  k : Nat
  t : Tr
/-- the start names no registers, so they can be named -/
def Piece.plain (p : Piece) : Bool := p.d.masked && (p.A.stk.all V.lowE && ((p.A.sto.all fun q => q.2.lowE) && allF noE p.A.f))
structure Piece.Ok (R T : Nat) (p : Piece) : Prop where
  go : DK.go R T p.d p.k p.A.tag = some p.t
  plain : p.plain = true

/-- `tgt`: the piece with which a leaf goes on, or none at the end of the chain -/
def linked (T : Nat) (P : Nat → Piece) (tgt : AS → Option Nat) (A : AS) : Bool :=
  match tgt A with | some j => linkS T T (A.clip T (P j).A).sto (P j).A.sto && linkA T (A.clip T (P j).A) (P j).A | none => true

/-- Run through the pieces.  What is known is kept as data of a type `σ` with the meaning `kn`; `nx` computes the data for the next piece; at the end of
the chain `fin` must hold. -/
def runP {σ : Type} (kn : σ → Know) (nx : σ → AS → (σ → Bool) → Bool) (T : Nat) (P : Nat → Piece) (tgt : AS → Option Nat) (fin : σ → AS → Bool) : Nat → Nat → σ → Bool
  | 0, _, _ => false
  | n + 1, i, K => (P i).t.chk (kn K) fun A => match tgt A with
    | some j => dynOk T (P j).A (kn K) A && nx K A (runP kn nx T P tgt fin n j)
    | none => fin K A
/-- a cell that has only one value in the table -/
def constC (T a : Nat) : Bool := isRam a && (Nat.ble (gl T a) 0x3FFFF && Nat.beq (gl T a % 256) (gl T a / 256 % 256))
def Con (T : Nat) (ρ : Nat → Nat) : Prop := ∀ a, constC T a = true → ρ a = gl T a % 256
def conSto (T : Nat) (l : Sto) : Bool := l.all fun p => !constC T p.1 || (Nat.beq p.2.lo (gl T p.1 % 256) && Nat.beq p.2.hi (gl T p.1 % 256))
theorem baseV_rng {ρ : Nat → Nat} {a c l h x : Nat} (hc : Nat.ble 4 c = false) (hv : (baseV a c l h).den ρ x) : l ≤ x ∧ x ≤ h := by
  unfold baseV at hv
  rw [hc] at hv
  simp only [cond, V.mk'] at hv
  cases hb : Nat.beq l h
  · rw [hb] at hv; exact ⟨hv.1, hv.2.1⟩
  · rw [hb] at hv
    have := Nat.eq_of_beq_eq_true hb
    have h1 : l ≤ x := hv.1
    have h2 : x ≤ l := hv.2.1
    exact ⟨h1, by omega⟩
/-- a cell that the store does not mention lies in the range of the table -/
theorem Sat.rng {R T : Nat} {ρ : Nat → Nat} {b : Nat} {A : AS} {s : S} (hs : Sat R T ρ b A s) {a : Nat} (hr : isRam a = true) (hl : look A.sto a = none)
    (hc : gl T a ≤ 0x3FFFF) : gl T a % 256 ≤ s.m.ram a ∧ s.m.ram a ≤ gl T a / 256 % 256 := by
  have h := (hs.cells a (Bool.or_eq_true_iff.2 (.inl hr))).1
  unfold cellV at h; rw [hl] at h
  refine baseV_rng ?_ h
  have : cls T a < 4 := by unfold cls; omega
  cases hb : Nat.ble 4 (cls T a)
  · rfl
  · have := Nat.le_of_ble_eq_true hb; omega
theorem Sat.con {R T : Nat} {ρ : Nat → Nat} {b : Nat} {A : AS} {s : S} (hs : Sat R T ρ b A s) (h : conSto T A.sto = true) : Con T s.m.ram := by
  intro a ha
  have ha' := ha
  simp only [constC, Bool.and_eq_true, Nat.ble_eq] at ha
  have he := Nat.eq_of_beq_eq_true ha.2.2
  cases hl : look A.sto a with
  | none => have := hs.rng ha.1 hl ha.2.1; omega
  | some v =>
    have h1 := List.all_eq_true.1 h _ (look_mem hl)
    simp only [ha', Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
    have h2 := (hs.cells a (Bool.or_eq_true_iff.2 (.inl ha.1))).1
    unfold cellV at h2; rw [hl] at h2
    have := Nat.eq_of_beq_eq_true h1.1
    have := Nat.eq_of_beq_eq_true h1.2
    have h3 : v.lo ≤ s.m.ram a := h2.1
    have h4 : s.m.ram a ≤ v.hi := h2.2.1
    omega
theorem Con.tag {R T : Nat} {ρ r : Nat → Nat} (h : Con T r) (f : File Nat) : Con T (tagρ (reb R ρ r) f) := by
  intro a ha
  have hr := isRam_iff.1 (Bool.and_eq_true_iff.1 ha).1
  rw [tagρ_agree _ _ a (by omega), reb_ram (by omega) (by omega)]; exact h a ha
/-- `nx` keeps only what is true -/
def NxOk {σ : Type} (kn : σ → Know) (nx : σ → AS → (σ → Bool) → Bool) (T : Nat) : Prop :=
  ∀ K A f, nx K A f = true → ∃ K', f K' = true ∧ ∀ r0 ρ, Con T ρ → (nextA T (kn K) A).ok r0 ρ → (kn K').ok r0 ρ

theorem runP_ok {σ : Type} {kn : σ → Know} {nx : σ → AS → (σ → Bool) → Bool} {R T : Nat} (hnx : NxOk kn nx T) {P : Nat → Piece} {tgt : AS → Option Nat}
    {fin : σ → AS → Bool} {N : Nat} (hC : ∀ i, i < N → conSto T (P i).A.sto = true) (hP : ∀ i, i < N → (P i).Ok R T) (hT : linkT T T [] [] = true)
    (hL : ∀ i, i < N → ∀ A, Tr.Mem (P i).t A → linked T P tgt A = true ∧ ∀ j, tgt A = some j → j < N) {s0 : S} {b : Nat} {r0 : Nat → Nat} :
    ∀ (n i : Nat) {K : σ} {ρ : Nat → Nat} {s : S} {m : Nat}, i < N → runP kn nx T P tgt fin n i K = true → Env R T ρ → Sat R T ρ b (P i).A.tag s →
      Fr2 R b s0 ρ → (kn K).ok r0 ρ →
      (∀ K' A' ρ' s' j, j < m → (∃ q, q < N ∧ Tr.Mem (P q).t A') → fin K' A' = true → tgt A' = none → Env R T ρ' → Sat R T ρ' b A' s' → Fr2 R b s0 ρ' →
        (kn K').ok r0 ρ' → Ok j s') → Ok m s := by
  intro n
  induction n with
  | zero => intro i K ρ s m _ h; cases h
  | succ n ih =>
    intro i K ρ s m hi h En hs hF hK hfin
    have hp := hP i hi
    have hpl := hp.plain
    simp only [Piece.plain, Bool.and_eq_true] at hpl
    have hN : IntOk R T ρ b (P i).d (Tr.Mem (P i).t) m := by intro h0; rw [hpl.1] at h0; cases h0
    refine (run_ok En hN (P i).k (Nat.le_refl m) hs (fun _ h => h)).2 hp.go fun A' s' j hj hh hs' => ?_
    have h1 := Tr.chk_ok hK hh h
    obtain ⟨h2, h3⟩ := hL i hi A' hh.mem
    cases ht : tgt A' with
    | none => simp only [ht] at h1; exact hfin K A' ρ s' j hj ⟨i, hi, hh.mem⟩ h1 ht En hs' hF hK
    | some q =>
      simp only [ht, Bool.and_eq_true] at h1
      have hq := h3 q ht
      unfold linked at h2; rw [ht] at h2
      simp only [Bool.and_eq_true] at h2
      obtain ⟨E1, S1⟩ := link_okP (linkS_P hT h2.1) h2.2 (hs'.clip hK h1.1)
      have hpq := (hP q hq).plain
      simp only [Piece.plain, Bool.and_eq_true] at hpq
      obtain ⟨K1, hr, hK1⟩ := hnx K A' _ h1.2
      refine ih q hq hr (E1.tag s'.f) (S1.tag hpq.2.1 hpq.2.2.1 hpq.2.2.2) (hF.next hs' s'.f) (hK1 _ _ ((S1.con (hC q hq)).tag _) (nextA_ok En hK hs')) ?_
      intro K' A'' ρ' s'' j' hj' a0 a1 a2 a3 a4 a5 a6
      exact hfin K' A'' ρ' s'' j' (by omega) a0 a1 a2 a3 a4 a5 a6
end DK
