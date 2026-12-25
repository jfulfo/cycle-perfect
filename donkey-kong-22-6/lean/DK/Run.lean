import DK.Abs
/-!
# Running symbolic states from one chosen address to the next

`tree` follows a symbolic state until every path has reached an address in `stop`, and returns the tree of cases.  Only partial
correctness is needed: nothing here claims that the game reaches these addresses, only that nothing else can happen first.  Hence no
termination argument is needed for the game's loops.
-/
namespace DK

inductive Tr
  | leaf (s : AS)
  | br (l : List (List C × Tr))
deriving Inhabited

inductive Tr.Hit (ρ : Nat → Nat) : Tr → AS → Prop
  | leaf (s) : Hit ρ (.leaf s) s
  | br (l : List (List C × Tr)) (r : List C × Tr) (s) : r ∈ l → allC ρ r.1 → Hit ρ r.2 s → Hit ρ (.br l) s

/-- the program address where a screen without rivets is declared completed: the next two instructions set the mode to 16h -/
def goal : Nat := 0x1E85
/-- For `n` more steps the screen is not completed: the mode of the game (cell 600A) is 0C (play) or 0D (Jumpman has died), never anything else, in
particular not 16h (level completed); and in play the program is never at `goal`.  When the mode has become 0D, this attempt is over and nothing more is
claimed. -/
def Ok : Nat → S → Prop
  | 0, _ => True
  | n + 1, s => (s.m.ram 0x600A = 0x0C ∨ s.m.ram 0x600A = 0x0D) ∧ (s.m.ram 0x600A = 0x0C → s.pc ≠ goal ∧ ∀ s', Next s s' → Ok n s')

theorem Ok.mono {n s} (h : Ok (n + 1) s) : Ok n s := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih => exact ⟨h.1, fun hm => ⟨(h.2 hm).1, fun s' hn => ih ((h.2 hm).2 s' hn)⟩⟩
theorem Ok.le {m n s} (h : Ok n s) (hm : m ≤ n) : Ok m s := by
  induction n with
  | zero => have : m = 0 := by omega
            subst this; trivial
  | succ n ih => by_cases h' : m = n + 1
                 · subst h'; exact h
                 · exact ih h.mono (by omega)

/-- cut a range at the given points -/
def cutV (v : V) : List Nat → List V
  | [] => [v]
  | p :: ps => bif Nat.blt v.lo p && Nat.ble p v.hi then .mk' v.e (v.lo, p - 1) :: cutV (.mk' v.e (p, v.hi)) ps else cutV v ps

theorem cutV_ok {ρ v x} (h : V.den ρ v x) (ps) : ∃ w ∈ cutV v ps, w.den ρ x := by
  induction ps generalizing v with
  | nil => exact ⟨v, List.mem_singleton.2 rfl, h⟩
  | cons p ps ih =>
    simp only [cutV]
    cases hb : (Nat.blt v.lo p && Nat.ble p v.hi)
    · exact ih h
    · simp only [cond]
      by_cases hx : x < p
      · exact ⟨_, List.mem_cons_self, V.den_mk' ⟨h.1, by simp only; omega⟩ h.2.2.2⟩
      · obtain ⟨w, hw, hw'⟩ := ih (V.den_mk' (e := v.e) (p := (p, v.hi)) ⟨by simp only; omega, h.2.1⟩ h.2.2.2)
        exact ⟨w, List.mem_cons_of_mem _ hw, hw'⟩

/-- a piece with one value that contradicts the known zero bits is dropped -/
def keepP (z : Nat) (w : V) : Bool := bif Nat.beq w.lo w.hi then Nat.beq (w.lo &&& z) 0 else true
theorem keepP_ok {ρ v w x} (h : V.den ρ v x) (hw : w.den ρ x) : keepP v.z w = true := by
  unfold keepP
  cases hb : Nat.beq w.lo w.hi
  · rfl
  · rw [← hw.eq hb, h.2.2.1]; rfl

/-- a search tree -/
inductive CT (α : Type)
  | nil
  | node (l : CT α) (k : Nat) (v : α) (r : CT α)
deriving Repr, Inhabited
def CT.find {α} : CT α → Nat → Option α
  | .nil, _ => none
  | .node l k v r, a => bif Nat.beq a k then some v else bif Nat.blt a k then l.find a else r.find a

/-- how to drive the execution; none of it has to be trusted -/
structure Drive where
  /-- addresses where a run ends, as a bit mask -/
  stop : Nat
  /-- before the instruction at this address, cut the range of this register at these points -/
  cuts : CT (R × List Nat)
  /-- the code runs with the interrupt masked -/
  masked : Bool
deriving Inhabited

def Drive.stops (d : Drive) (pc : Nat) : Bool := Nat.beq pc goal || Nat.beq (d.stop >>> pc % 2) 1
def pieces (d : Drive) (s : AS) : List (List C × AS) :=
  match d.cuts.find s.pc with
  | none => [([], s)]
  | some (q, ps) =>
    let v := s.f.get q
    bif Nat.beq v.lo v.hi then [([], s)]
    else match (cutV v ps).filter (keepP v.z) with
      | [_] => [([], s)]
      | l => l.map fun w => (addCond [] v w.lo w.hi, { s with f := s.f.put w q })

def Vclosed (v : V) : Bool := match v.e with | none => true | some (.k _) => true | _ => false
def allF (p : V → Bool) (f : File V) : Bool :=
  p f.a && (p f.b && (p f.c && (p f.d && (p f.e && (p f.h && (p f.l && (p f.xh && (p f.xl && (p f.yh && (p f.yl && (p f.sf &&
  (p f.zf && (p f.hf && (p f.pf && (p f.nf && (p f.cy && (p f.xf && (p f.t && p f.u))))))))))))))))))
theorem allF_ok {p f} (h : allF p f = true) (q : R) : p (f.get q) = true := by
  simp only [allF, Bool.and_eq_true] at h
  cases q <;> simp only [File.get, h]

def noE (v : V) : Bool := match v.e with | none => true | _ => false
/-- saving and restoring F keeps the undocumented bits within this range -/
def xfKept (v : V) : Bool := Nat.ble v.hi 0x28 && (Nat.beq v.z 0 && ((Nat.beq v.lo 0 && noE v) || (Nat.beq v.lo v.hi && Nat.beq (v.lo &&& 0x28) v.lo)))
def bitR (v : V) : Bool := Nat.ble v.hi 1
def byteR (v : V) : Bool := Nat.ble v.hi 255
/-- the registers have sensible ranges, so that an interrupt can save and restore them -/
def regsOk (f : File V) : Bool :=
  xfKept f.xf && (bitR f.sf && (bitR f.zf && (bitR f.hf && (bitR f.pf && (bitR f.nf && (bitR f.cy && (byteR f.a && (byteR f.b && (byteR f.c &&
  (byteR f.d && (byteR f.e && (byteR f.h && (byteR f.l && (byteR f.xh && (byteR f.xl && (byteR f.yh && (byteR f.yl && (isTop f.t && isTop f.u))))))))))))))))))
where isTop (v : V) : Bool := Nat.beq v.lo 0 && (Nat.beq v.hi 255 && (Nat.beq v.z 0 && noE v))
/-- the state does not refer to the memory at the start, so it survives an interrupt -/
def AS.closed (s : AS) : Bool :=
  allF Vclosed s.f && (regsOk s.f && s.stk.all Vclosed && (s.sto.isEmpty && (Nat.ble s.stk.length 0x30 && Nat.blt s.pc 0x4000)))

/-- An interrupt is impossible here, or harmless because the state is closed. -/
def guardOk (T : Nat) (d : Drive) (s : AS) : Bool :=
  bif d.masked then Nat.beq (cellV T s.sto maskCell).hi 0 || quiet s.pc else s.closed

def mapO {α β} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: l => match f a with
    | some b => match mapO f l with | some l' => some (b :: l') | none => none
    | none => none
theorem mapO_ok {α β} {f : α → Option β} {l l'} (h : mapO f l = some l') {a} (ha : a ∈ l) : ∃ b ∈ l', f a = some b := by
  induction l generalizing l' with
  | nil => cases ha
  | cons x l ih =>
    simp only [mapO] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hl : mapO f l with
      | none => simp [hx, hl] at h
      | some l'' =>
        simp only [hx, hl, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.1 ha with rfl | ha
        · exact ⟨y, List.mem_cons_self, hx⟩
        · obtain ⟨b, hb, hb'⟩ := ih hl ha
          exact ⟨b, List.mem_cons_of_mem _ hb, hb'⟩

def mkBr : List (List C × Tr) → Tr
  | [([], t)] => t
  | l => .br l
theorem mkBr_ok {ρ l r s} (h : r ∈ l) (hc : allC ρ r.1) (ht : Tr.Hit ρ r.2 s) : Tr.Hit ρ (mkBr l) s := by
  unfold mkBr
  split
  · simp only [List.mem_singleton] at h; subst h; exact ht
  · exact .br _ r s h hc ht

/-- a leaf of the tree, whatever the conditions on the way -/
inductive Tr.Mem : Tr → AS → Prop
  | leaf (s) : Mem (.leaf s) s
  | br (l : List (List C × Tr)) (r : List C × Tr) (s) : r ∈ l → Mem r.2 s → Mem (.br l) s
theorem Tr.Hit.mem {ρ t s} (h : Tr.Hit ρ t s) : Tr.Mem t s := by
  induction h with
  | leaf s => exact .leaf s
  | br l r s hr _ _ ih => exact .br l r s hr ih
theorem mkBr_mem {l r s} (h : r ∈ l) (ht : Tr.Mem r.2 s) : Tr.Mem (mkBr l) s := by
  unfold mkBr
  split
  · simp only [List.mem_singleton] at h; subst h; exact ht
  · exact .br _ r s h ht

/-- Jumpman has died (mode 0D), so there is nothing left to show -/
def ended (T : Nat) (s : AS) : Bool :=
  let v := cellV T s.sto 0x600A
  Nat.beq v.lo 0x0D && Nat.beq v.hi 0x0D
/-- the mode is 0C -/
def live (T : Nat) (s : AS) : Bool :=
  let v := cellV T s.sto 0x600A
  Nat.beq v.lo 0x0C && Nat.beq v.hi 0x0C

mutual
/-- run until `stop` -/
def tree (R T : Nat) (d : Drive) : Nat → AS → Option Tr
  | 0, _ => none
  | n + 1, s => bif d.stops s.pc then some (.leaf s) else go R T d n s
/-- the same, but the first instruction is executed even if it is at a stop address -/
def go (R T : Nat) (d : Drive) : Nat → AS → Option Tr
  | 0, _ => none
  | n + 1, s =>
    bif ended T s then some (.br []) else
    bif guardOk T d s && (live T s && !Nat.beq s.pc goal) then
      match mapO (fun p => match astep R T p.2 with
          | some l => match mapO (fun r => match tree R T d n r.2 with | some t => some (r.1, t) | none => none) l with
            | some l' => some (p.1, mkBr l')
            | none => none
          | none => none) (pieces d s) with
      | some l => some (mkBr l)
      | none => none
    else none
end

section
variable {R T : Nat} {ρ : Nat → Nat} {b : Nat}

theorem pieces_ok {d : Drive} {A : AS} {s : S} (hs : Sat R T ρ b A s) :
    ∃ p ∈ pieces d A, allC ρ p.1 ∧ Sat R T ρ b p.2 s := by
  have h0 : ∃ p ∈ [(([] : List C), A)], allC ρ p.1 ∧ Sat R T ρ b p.2 s :=
    ⟨_, List.mem_singleton.2 rfl, (by intro c hc; cases hc), hs⟩
  unfold pieces
  cases d.cuts.find A.pc with
  | none => exact h0
  | some r =>
    obtain ⟨q, ps⟩ := r
    simp only
    cases Nat.beq (A.f.get q).lo (A.f.get q).hi
    · obtain ⟨w, hw, hw'⟩ := cutV_ok (hs.f q) ps
      have hw := List.mem_filter.2 ⟨hw, keepP_ok (hs.f q) hw'⟩
      simp only [cond]
      split
      · exact h0
      refine ⟨_, List.mem_map.2 ⟨w, hw, rfl⟩, addCond_ok (by intro c hc; cases hc) (hs.f q) hw'.1 hw'.2.1, ?_⟩
      have := hs.put q hw'
      have hf : s.f.put (s.f.get q) q = s.f := by cases q <;> rfl
      rw [hf] at this; exact this
    · exact h0

/-- What has to be known about interrupts in unmasked code. -/
def IntOk (R T : Nat) (ρ : Nat → Nat) (b : Nat) (d : Drive) (q : AS → Prop) (n : Nat) : Prop :=
  d.masked = false → ∀ (A : AS) (s : S) (m k : Nat) (t : Tr), m < n → Sat R T ρ b A s → A.closed = true → go R T d k A = some t →
    (∀ A', Tr.Mem t A' → q A') → s.m.ram maskCell = 1 → Ok m (DK.nmi s)

theorem live_ok {A : AS} {s : S} (h : live T A = true) (hs : Sat R T ρ b A s) : s.m.ram 0x600A = 0x0C := by
  have h5 := (hs.cells 0x600A (by decide)).1
  have h6 := h5.1; have h7 := h5.2.1
  simp only [live, Bool.and_eq_true, Nat.beq_eq] at h
  omega
theorem run_ok (En : Env R T ρ) {d : Drive} {q : AS → Prop} {n : Nat} (hN : IntOk R T ρ b d q n) :
    ∀ (k : Nat) {A : AS} {s : S} {t : Tr} {m : Nat}, m ≤ n → Sat R T ρ b A s → (∀ A', Tr.Mem t A' → q A') →
      ((tree R T d k A = some t → (∀ A' s' j, j ≤ m → Tr.Hit ρ t A' → Sat R T ρ b A' s' → Ok j s') → Ok m s) ∧
       (go R T d k A = some t → (∀ A' s' j, j < m → Tr.Hit ρ t A' → Sat R T ρ b A' s' → Ok j s') → Ok m s)) := by
  intro k
  induction k with
  | zero => intro A s t m _ _ _; exact ⟨fun h => by simp [tree] at h, fun h => by simp [go] at h⟩
  | succ k ih =>
    intro A s t m hmn hs hq
    constructor
    · intro h hl
      simp only [tree] at h
      cases hst : d.stops A.pc
      · simp only [hst, cond] at h
        exact (ih hmn hs hq).2 h fun A' s' j hj => hl A' s' j (Nat.le_of_lt hj)
      · simp only [hst, cond, Option.some.injEq] at h
        subst h
        exact hl A s m (Nat.le_refl _) (.leaf _) hs
    · intro h hl
      have hgo := h
      cases m with
      | zero => trivial
      | succ m =>
      simp only [go] at h
      cases hend : ended T A
      case true =>
        have h5 := (hs.cells 0x600A (by decide)).1
        have h6 := h5.1; have h7 := h5.2.1
        simp only [ended, Bool.and_eq_true, Nat.beq_eq] at hend
        exact ⟨.inr (by omega), fun hm => by omega⟩
      simp only [hend, cond] at h
      cases hg : (guardOk T d A && (live T A && !Nat.beq A.pc goal))
      · simp [hg] at h
      simp only [hg] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg
      split at h
      case h_2 => cases h
      rename_i l hml
      simp only [Option.some.injEq] at h
      have hlive := live_ok hg.2.1 hs
      refine ⟨.inl hlive, fun _ => ⟨by rw [hs.pc]; exact Nat.ne_of_beq_eq_false hg.2.2, ?_⟩⟩
      intro s' hn
      obtain ⟨p, hp, hpc, hps⟩ := pieces_ok (d := d) hs
      obtain ⟨bt, hbt, hpt⟩ := mapO_ok hml hp
      try simp only at hpt
      split at hpt
      case h_2 => cases hpt
      rename_i la hla
      split at hpt
      case h_2 => cases hpt
      rename_i lb hlb
      simp only [Option.some.injEq] at hpt
      rcases astep_ok En hps hla hn with ⟨r, hr, hrc, hrs⟩ | ⟨h1, h2, h3⟩
      · obtain ⟨x, hx, hrx⟩ := mapO_ok hlb hr
        try simp only at hrx
        split at hrx
        case h_2 => cases hrx
        rename_i tr htr
        simp only [Option.some.injEq] at hrx
        refine (ih (by omega) hrs ?_).1 htr ?_
        · intro A' hm'
          subst h
          refine hq A' (mkBr_mem hbt ?_)
          rw [← hpt]
          refine mkBr_mem hx ?_
          rw [← hrx]; exact hm'
        intro A' s'' j hj hhit hsat
        refine hl A' s'' j (by omega) ?_ hsat
        subst h
        refine mkBr_ok hbt ?_ ?_
        · rw [← hpt]; exact hpc
        · rw [← hpt]
          refine mkBr_ok hx ?_ ?_
          · rw [← hrx]; exact hrc
          · rw [← hrx]; exact hhit
      · subst h3
        cases hmk : d.masked
        · refine hN hmk A s m _ t (by omega) hs ?_ hgo hq h1
          have := hg.1; simp only [guardOk, hmk, cond] at this; exact this
        · have hgd := hg.1
          simp only [guardOk, hmk, cond, Bool.or_eq_true] at hgd
          rcases hgd with hgd | hgd
          · have h4 := Nat.eq_of_beq_eq_true hgd
            have h5 := (hs.cells maskCell (by decide)).1.2.1
            omega
          · rw [← hs.pc, h2] at hgd; cases hgd
end

/-! ### Weakening at the end of a run -/
def V.sub (v w : V) : Bool :=
  Nat.ble w.lo v.lo && (Nat.ble v.hi w.hi && ((Nat.beq w.z 0 || Nat.beq w.z v.z) && match w.e with
    | none => true
    | some e => match v.e with | some e' => e'.beq e | none => false))
theorem V.sub_ok {ρ v w x} (h : V.sub v w = true) (hv : v.den ρ x) : w.den ρ x := by
  simp only [V.sub, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h3 : x &&& w.z = 0 := by
    rw [Bool.or_eq_true] at h3
    rcases h3 with h3 | h3
    · rw [Nat.eq_of_beq_eq_true h3]; simp
    · rw [Nat.eq_of_beq_eq_true h3]; exact hv.2.2.1
  refine ⟨Nat.le_trans h1 hv.1, Nat.le_trans hv.2.1 h2, h3, ?_⟩
  intro e he
  rw [he] at h4
  cases hve : v.e with
  | none => simp [hve] at h4
  | some e' => simp only [hve] at h4; rw [← E.beq_eq h4]; exact hv.2.2.2 _ hve

def subStk : List V → List V → Bool
  | [], [] => true
  | v :: l, w :: l' => V.sub v w && subStk l l'
  | _, _ => false
theorem subStk_ok {ρ ram l l' sp} (h : subStk l l' = true) (hs : SatStk ρ ram sp l) : SatStk ρ ram sp l' ∧ l'.length = l.length := by
  induction l generalizing l' sp with
  | nil => cases l' with
    | nil => exact ⟨trivial, rfl⟩
    | cons _ _ => simp [subStk] at h
  | cons v l ih => cases l' with
    | nil => simp [subStk] at h
    | cons w l' =>
      simp only [subStk, Bool.and_eq_true] at h
      have := ih h.2 hs.2
      exact ⟨⟨V.sub_ok h.1 hs.1, this.1⟩, by simp only [List.length_cons, this.2]⟩

def subF (f g : File V) : Bool :=
  f.a.sub g.a && (f.b.sub g.b && (f.c.sub g.c && (f.d.sub g.d && (f.e.sub g.e && (f.h.sub g.h && (f.l.sub g.l && (f.xh.sub g.xh &&
  (f.xl.sub g.xl && (f.yh.sub g.yh && (f.yl.sub g.yl && (f.sf.sub g.sf && (f.zf.sub g.zf && (f.hf.sub g.hf && (f.pf.sub g.pf &&
  (f.nf.sub g.nf && (f.cy.sub g.cy && (f.xf.sub g.xf && (f.t.sub g.t && f.u.sub g.u))))))))))))))))))
theorem subF_ok {f g} (h : subF f g = true) (q : R) : (f.get q).sub (g.get q) = true := by
  simp only [subF, Bool.and_eq_true] at h
  cases q <;> simp only [File.get, h]

def AS.sub (T : Nat) (s w : AS) : Bool :=
  Nat.beq s.pc w.pc && (subF s.f w.f && (subStk s.stk w.stk &&
    (s.sto.all (fun p => !fresh w.sto p.1) && w.sto.all (fun p => !inStk p.1 && (cellV T s.sto p.1).sub p.2))))

theorem look_mem {sto : Sto} {a v} (h : look sto a = some v) : (a, v) ∈ sto := by
  induction sto with
  | nil => simp [look] at h
  | cons p l ih =>
    obtain ⟨c, w⟩ := p
    simp only [look] at h
    cases hb : Nat.beq a c
    · simp only [hb, cond] at h; exact List.mem_cons_of_mem _ (ih h)
    · simp only [hb, cond, Option.some.injEq] at h
      rw [Nat.eq_of_beq_eq_true hb, h]; exact List.mem_cons_self

theorem AS.sub_ok {R T ρ b} {A W : AS} {s : S} (h : A.sub T W = true) (hs : Sat R T ρ b A s) : Sat R T ρ b W s := by
  simp only [AS.sub, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hk := subStk_ok h3 hs.stk
  have hn : ∀ a, look W.sto a = none → look A.sto a = none := by
    intro a ha
    cases hl : look A.sto a with
    | none => rfl
    | some v => have := h4 _ (look_mem hl); simp [fresh, ha] at this
  refine { hs with pc := ?_, f := ?_, sp := ?_, len := ?_, stk := hk.1, cells := ?_, sto := ?_, v := ?_ }
  · rw [hs.pc]; exact Nat.eq_of_beq_eq_true h1
  · intro q; exact V.sub_ok (subF_ok h2 q) (hs.f q)
  · rw [hk.2]; exact hs.sp
  · rw [hk.2]; exact hs.len
  · intro a ha
    refine ⟨?_, (hs.cells a ha).2⟩
    have hc := (hs.cells a ha).1
    unfold cellV
    cases hl : look W.sto a with
    | none => simp only [cellV, hn a hl] at hc; exact hc
    | some w => exact V.sub_ok (h5 _ (look_mem hl)).2 hc
  · intro a ha
    cases hl : look W.sto a with
    | none => rfl
    | some w => have := (h5 _ (look_mem hl)).1; simp only at this; rw [ha] at this; cases this
  · intro a ha hc hl; exact hs.v a ha hc (hn a hl)

def Tr.all (p : AS → Bool) : Nat → Tr → Bool
  | 0, _ => false
  | _ + 1, .leaf s => p s
  | n + 1, .br l => l.all fun r => Tr.all p n r.2
theorem Tr.all_ok {p t s} (h : Tr.Mem t s) : ∀ {n}, Tr.all p n t = true → p s = true := by
  induction h with
  | leaf s => intro n h; cases n <;> simp_all [Tr.all]
  | br l r s hr _ ih =>
    intro n h
    cases n with
    | zero => simp [Tr.all] at h
    | succ n => simp only [Tr.all, List.all_eq_true] at h; exact ih (h r hr)

end DK
