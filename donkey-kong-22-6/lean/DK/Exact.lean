import DK.Cert
import DK.Chain
/-!
# The code itself as the model of Jumpman

`go` returns, for a piece of code, the tree of all cases, with the conditions on the memory at the start and the written cells as formulas over it.
So the tree is an exact model of the piece.  `Tr.chk` evaluates it for given contents of some cells; a condition on a cell that is not given counts
as possible.  `chk_ok`: what holds for all leaves that remain holds for the leaf that the machine takes.
-/
namespace DK
open Lean Elab Term

/-- the value of a cell: a number, or "the value that cell `a` had in the memory `r0` at the start of the frame" -/
inductive KV | n (x : Nat) | s (a : Nat)
def KV.den (r0 : Nat → Nat) : KV → Nat | .n x => x | .s a => r0 a
/-- what is known about the memory at the start of the piece; `none`: nothing -/
abbrev Know := Nat → Option KV
def Know.ok (K : Know) (r0 ρ : Nat → Nat) : Prop := ∀ a v, K a = some v → ρ a = v.den r0

def KV.f1 (f : Nat → Nat) : Option KV → Option KV | some (.n a) => some (.n (f a)) | _ => none
def KV.f2 (f : Nat → Nat → Nat) : Option KV → Option KV → Option KV | some (.n a), some (.n b) => some (.n (f a b)) | _, _ => none
def KV.f3 (f : Nat → Nat → Nat → Nat) : Option KV → Option KV → Option KV → Option KV | some (.n a), some (.n b), some (.n c) => some (.n (f a b c)) | _, _, _ => none
def KV.cell (K : Know) : Option KV → Option KV → Option KV | some (.n x), some (.n y) => K (x * 256 + y) | _, _ => none
def E.at (K : Know) : E → Option KV
  | .k n => some (.n n)
  | .v a => K a
  | .rd h l => KV.cell K (h.at K) (l.at K)
  | .o1 o x => KV.f1 (ev1 o) (x.at K)
  | .o2 o x y => KV.f2 (ev2 o) (x.at K) (y.at K)
  | .o3 o x y z => KV.f3 (ev3 o) (x.at K) (y.at K) (z.at K)

theorem KV.f1_some {f o v} (h : KV.f1 f o = some v) : ∃ a, o = some (.n a) ∧ v = .n (f a) := by
  unfold KV.f1 at h
  split at h
  · rename_i a; exact ⟨a, rfl, (Option.some.inj h).symm⟩
  · cases h
theorem KV.f2_some {f o o' v} (h : KV.f2 f o o' = some v) : ∃ a b, o = some (.n a) ∧ o' = some (.n b) ∧ v = .n (f a b) := by
  unfold KV.f2 at h
  split at h
  · rename_i a b; exact ⟨a, b, rfl, rfl, (Option.some.inj h).symm⟩
  · cases h
theorem KV.f3_some {f o o' o'' v} (h : KV.f3 f o o' o'' = some v) : ∃ a b c, o = some (.n a) ∧ o' = some (.n b) ∧ o'' = some (.n c) ∧ v = .n (f a b c) := by
  unfold KV.f3 at h
  split at h
  · rename_i a b c; exact ⟨a, b, c, rfl, rfl, rfl, (Option.some.inj h).symm⟩
  · cases h
theorem KV.cell_some {K o o' v} (h : KV.cell K o o' = some v) : ∃ a b, o = some (.n a) ∧ o' = some (.n b) ∧ K (a * 256 + b) = some v := by
  unfold KV.cell at h
  split at h
  · rename_i a b; exact ⟨a, b, rfl, rfl, h⟩
  · cases h

theorem E.at_ok {K : Know} {r0 ρ : Nat → Nat} (h : K.ok r0 ρ) : ∀ {e : E} {v : KV}, e.at K = some v → e.ev ρ = v.den r0 := by
  intro e
  induction e with
  | k m => intro v hv; cases hv; rfl
  | v a => intro v hv; exact h a v hv
  | rd x y ihx ihy =>
    intro v hv
    obtain ⟨a, b, ha, hb, hk⟩ := KV.cell_some hv
    have h1 := ihx ha; have h2 := ihy hb
    simp only [KV.den] at h1 h2
    simp only [E.ev, h1, h2]; exact h _ _ hk
  | o1 o x ih =>
    intro v hv
    obtain ⟨a, ha, rfl⟩ := KV.f1_some hv
    have h1 := ih ha
    simp only [KV.den] at h1 ⊢
    simp only [E.ev, h1]
  | o2 o x y ihx ihy =>
    intro v hv
    obtain ⟨a, b, ha, hb, rfl⟩ := KV.f2_some hv
    have h1 := ihx ha; have h2 := ihy hb
    simp only [KV.den] at h1 h2 ⊢
    simp only [E.ev, h1, h2]
  | o3 o x y z ihx ihy ihz =>
    intro v hv
    obtain ⟨a, b, c, ha, hb, hc, rfl⟩ := KV.f3_some hv
    have h1 := ihx ha; have h2 := ihy hb; have h3 := ihz hc
    simp only [KV.den] at h1 h2 h3 ⊢
    simp only [E.ev, h1, h2, h3]

/-- the condition may hold -/
def C.may (K : Know) (c : C) : Bool := match c.e.at K with | some (.n n) => Nat.ble c.lo n && Nat.ble n c.hi | _ => true
theorem C.may_ok {K : Know} {r0 ρ : Nat → Nat} (h : K.ok r0 ρ) {c : C} (hc : c.ok ρ) : c.may K = true := by
  unfold C.may
  split
  · rename_i n hn
    have := E.at_ok h hn
    unfold C.ok at hc; rw [this] at hc
    simp only [Bool.and_eq_true, Nat.ble_eq]; exact hc
  · rfl

mutual
/-- every leaf that may be reached satisfies `p` -/
def Tr.chk (K : Know) (p : AS → Bool) : Tr → Bool
  | .leaf s => p s
  | .br l => Tr.chkL K p l
def Tr.chkL (K : Know) (p : AS → Bool) : List (List C × Tr) → Bool
  | [] => true
  | (c, t) :: l => (!(c.all fun c => c.may K) || t.chk K p) && Tr.chkL K p l
end
theorem Tr.chkL_ok {K : Know} {p : AS → Bool} {l : List (List C × Tr)} (h : Tr.chkL K p l = true) {r} (hr : r ∈ l) (hc : (r.1.all fun c => c.may K) = true) : r.2.chk K p = true := by
  induction l with
  | nil => cases hr
  | cons q l ih =>
    obtain ⟨c, t⟩ := q
    simp only [Tr.chkL, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hr with rfl | hr
    · have := h.1; simp only at hc; rw [hc] at this; simpa using this
    · exact ih h.2 hr
theorem Tr.chk_ok {K : Know} {r0 ρ : Nat → Nat} (hK : K.ok r0 ρ) {p : AS → Bool} {t : Tr} {A : AS} (hh : Tr.Hit ρ t A) : t.chk K p = true → p A = true := by
  induction hh with
  | leaf s => intro h; exact h
  | br l r s hr hc _ ih =>
    intro h
    exact ih (Tr.chkL_ok h hr (List.all_eq_true.2 fun c hc' => C.may_ok hK (hc c hc')))

/-- the value of `v`, if it is known -/
def V.at (K : Know) (v : V) : Option KV := bif Nat.beq v.lo v.hi then some (.n v.lo) else match v.e with | some e => e.at K | none => none
theorem V.at_ok {K : Know} {r0 ρ : Nat → Nat} (h : K.ok r0 ρ) {v : V} {x : Nat} {n : KV} (hv : v.den ρ x) (hn : v.at K = some n) : x = n.den r0 := by
  unfold V.at at hn
  cases hb : Nat.beq v.lo v.hi
  · simp only [hb, cond] at hn
    split at hn
    · rename_i e he
      have := hv.2.2.2 e he
      rw [E.at_ok h hn] at this; exact this.symm
    · cases hn
  · simp only [hb, cond, Option.some.injEq] at hn
    subst hn
    have := Nat.eq_of_beq_eq_true hb
    have h1 := hv.1; have h2 := hv.2.1
    show x = v.lo
    omega

/-- what is known about a cell at a leaf: written by the piece (`w`), or a cell that it cannot write (`kept`) -/
def nextC (K : Know) (a : Nat) (ram kept : Bool) (w : Option V) : Option KV :=
  bif ram then match w with | some v => v.at K | none => bif kept then K a else none else none
theorem nextC_some {K : Know} {a : Nat} {n : KV} {ram kept : Bool} {w : Option V} (h : nextC K a ram kept w = some n) :
    ram = true ∧ ((∃ v, w = some v ∧ v.at K = some n) ∨ (w = none ∧ kept = true ∧ K a = some n)) := by
  unfold nextC at h
  cases ram
  · cases h
  refine ⟨rfl, ?_⟩
  cases w with
  | some v => exact .inl ⟨v, rfl, h⟩
  | none =>
    cases kept
    · cases h
    · exact .inr ⟨rfl, rfl, h⟩
def nextK (T : Nat) (K : Know) (A : AS) : Know := fun a => nextC K a (isRam a) (keptC (cls T a)) (look A.sto a)
theorem cell_of_ram {a : Nat} (h : isRam a = true) : isCell a = true := Bool.or_eq_true_iff.2 (.inl h)
theorem cellV_some {T : Nat} {l : Sto} {a : Nat} {v : V} (h : look l a = some v) : cellV T l a = v := by unfold cellV; rw [h]
theorem nextK_ok {R T : Nat} {ρ : Nat → Nat} {b : Nat} {K : Know} {r0 : Nat → Nat} (h : K.ok r0 ρ) {A : AS} {s : S} (hs : Sat R T ρ b A s) : (nextK T K A).ok r0 s.m.ram := by
  intro a n hn
  obtain ⟨hr, h1 | h1⟩ := nextC_some hn
  · obtain ⟨v, hv, hn⟩ := h1
    have h1 := (hs.cells a (cell_of_ram hr)).1
    rw [cellV_some hv] at h1
    exact V.at_ok h h1 hn
  · obtain ⟨hl, hk, hn⟩ := h1
    exact (hs.v a hr hk hl).trans (h a n hn)

/-- **One piece of code, exactly.**  `t` is the tree of all its cases.  If every leaf that the known cells `K` allow satisfies `p`, the machine can only
leave the piece in a state that satisfies `p`, with the cells as the leaf says. -/
theorem exact_piece {R T : Nat} {ρ : Nat → Nat} {b : Nat} (En : Env R T ρ) {d : Drive} (hd : d.masked = true) {k : Nat} {A : AS} {t : Tr}
    (h : go R T d k A = some t) {s : S} (hs : Sat R T ρ b A s) {K : Know} {r0 : Nat → Nat} (hK : K.ok r0 ρ) {p : AS → Bool} (hp : t.chk K p = true) {m : Nat}
    (hl : ∀ A' s' j, j < m → p A' = true → Sat R T ρ b A' s' → (nextK T K A').ok r0 s'.m.ram → Ok j s') : Ok m s := by
  have hN : IntOk R T ρ b d (fun _ => True) m := by intro h0; rw [hd] at h0; cases h0
  exact (run_ok En hN k (Nat.le_refl m) hs (fun _ _ => trivial)).2 h fun A' s' j hj hh hs' => hl A' s' j hj (Tr.chk_ok hK hh hp) hs' (nextK_ok hK hs')

partial def trExpr : Tr → Lean.Expr
  | .leaf s => mkApp (Lean.mkConst ``Tr.leaf) (toExpr s)
  | .br l => mkApp (Lean.mkConst ``Tr.br) (l.foldr (fun r e => mkApp3 (mkConst ``List.cons [Level.zero]) ty (mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) (mkApp (mkConst ``List [Level.zero]) (mkConst ``C)) (mkConst ``Tr)
      (r.1.foldr (fun c e => mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``C) (mkApp3 (mkConst ``C.mk) (toExpr c.e) (mkRawNatLit c.lo) (mkRawNatLit c.hi)) e) (mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``C)))
      (trExpr r.2)) e) (mkApp (mkConst ``List.nil [Level.zero]) ty))
where ty := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkApp (mkConst ``List [Level.zero]) (mkConst ``C)) (mkConst ``Tr)
unsafe def evalTrUnsafe (e : Lean.Expr) : MetaM (Option Tr) := Lean.Meta.evalExpr (Option Tr) (mkApp (mkConst ``Option [Level.zero]) (mkConst ``Tr)) e
@[implemented_by evalTrUnsafe] opaque evalTr (e : Lean.Expr) : MetaM (Option Tr)
/-- the tree that `t : Option Tr` evaluates to, as data; not trusted: the kernel compares it with `t` -/
elab "tree% " t:term : term => do
  let e ← instantiateMVars (← elabTermEnsuringType t (some (mkApp (mkConst ``Option [Level.zero]) (mkConst ``Tr))))
  match ← evalTr e with
  | some r => return ShareCommon.shareCommon' (trExpr r)
  | none => throwError "no tree"
end DK
