import DK.Cut
import DK.Chain
/-!
# The static part of a chain of exact pieces

`chainOk`: every piece can be started with named registers, every leaf either goes on with a piece whose start covers it, or fits one of the ends `K`.
`chain_ok`: with this check, the known cells may be followed through the whole chain by `runP`, and the machine arrives at one of the ends, with what
is then known about its cells.
-/
namespace DK
def atP (L : List Piece) (i : Nat) : Piece := L.getD i ⟨aF, { stop := 0, cuts := .nil, masked := true }, 0, .leaf aF⟩
/-- the end of the chain at which a leaf arrives -/
def endOf (K : List (Nat × AS)) (A : AS) : Option (Nat × AS) := K.find? fun e => Nat.beq A.pc e.2.pc
/-- a leaf at the end of the chain fits its end -/
def finOk (T : Nat) (K : List (Nat × AS)) (A : AS) : Bool := match endOf K A with
  | some e => linkS T e.1 (A.clip e.1 e.2).sto e.2.sto && linkA T (A.clip e.1 e.2) e.2 | none => false
/-- the known values lie in the ranges of that end, and the property `fin` holds -/
def finD {σ : Type} (kn : σ → Know) (K : List (Nat × AS)) (fin : σ → AS → Bool) (k : σ) (A : AS) : Bool :=
  match endOf K A with | some e => dynOk e.1 e.2 (kn k) A && fin k A | none => false
def leafOk (T : Nat) (L : List Piece) (g : AS → Option Nat) (K : List (Nat × AS)) (A : AS) : Bool :=
  linked T (atP L) g A && match g A with | some j => Nat.blt j L.length | none => finOk T K A
/-- one piece -/
def pieceOk (T : Nat) (L : List Piece) (g : AS → Option Nat) (K : List (Nat × AS)) (p : Piece) : Bool := p.plain && p.t.all (leafOk T L g K) 400
structure ChainOk (R T : Nat) (L : List Piece) (g : AS → Option Nat) (K : List (Nat × AS)) : Prop where
  self : linkT T T [] [] = true
  ends : ∀ e ∈ K, linkT T e.1 [] [] = true
  ok : ∀ p ∈ L, pieceOk T L g K p = true ∧ DK.go R T p.d p.k p.A.tag = some p.t

theorem atP_mem {L : List Piece} {i : Nat} (h : i < L.length) : atP L i ∈ L := by
  unfold atP; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h

theorem low_ghost {a : Nat} (h : a < 0x6C00) : a < 0x10014 := Nat.lt_of_lt_of_le h (by decide)
/-- what the interrupt has saved, in both forms -/
theorem Fr.toFr2 {R b s0 ρ} (h : Fr R b s0 ρ) (f : File Nat) : Fr2 R b s0 (tagρ ρ f) :=
  ⟨fun a h1 h2 => (tagρ_agree ρ f a h2).trans (h.1 a h1), fun a h1 h2 => (tagρ_agree ρ f a (low_ghost h2)).trans (h.2 a h1 h2)⟩
/-- take the names of the registers away again -/
def untag (σ ρ : Nat → Nat) (a : Nat) : Nat := bif Nat.blt a 0x10014 then ρ a else σ a
theorem untag_agree (σ ρ) : Agree ρ (untag σ ρ) := by intro a ha; unfold untag; rw [blt_iff.2 ha]; rfl
theorem untag_hi (σ ρ) {a : Nat} (h : 0x10014 ≤ a) : untag σ ρ a = σ a := by unfold untag; rw [blt_f h]; rfl
theorem Fr2.toFr {R b s0 ρ} (h : Fr2 R b s0 ρ) : Fr R b s0 (untag (snap R s0) ρ) :=
  ⟨fun a h1 => (Nat.lt_or_ge a 0x10014).elim (fun h2 => (untag_agree (snap R s0) ρ a h2).trans (h.1 a h1 h2)) (fun h2 => untag_hi (snap R s0) ρ h2),
   fun a h1 h2 => (untag_agree (snap R s0) ρ a (low_ghost h2)).trans (h.2 a h1 h2)⟩

theorem Fr2.reb {R T b s0 ρ A s} (h : Fr2 R b s0 ρ) (hs : Sat R T ρ b A s) : Fr2 R b s0 (DK.reb R ρ s.m.ram) := by
  have hb1 := hs.b1
  refine ⟨fun a ha ha' => (reb_gh ha).trans (h.1 a ha ha'), fun a h1 h2 => ?_⟩
  rw [reb_ram (by omega) (by omega), hs.top a h1 h2]; exact h.2 a h1 h2

/-- THE CHAIN: from a start that fits the first piece `i`, and with known cells `K` for which the calculation `runP` succeeds, the machine is safe if it
is safe from every end `K'` for which `fin` has been checked. -/
theorem chain_ok {R T : Nat} {L : List Piece} {g : AS → Option Nat} {Es : List (Nat × AS)} (hc : ChainOk R T L g Es)
    (hC : (L.all fun p => conSto T p.A.sto) = true) (hEs : (Es.all fun e => e.2.sto.all (fun p => p.2.lowE) && (e.2.stk.all V.lowE && allF noE e.2.f)) = true)
    {σ : Type} {kn : σ → Know} {nx : σ → AS → (σ → Bool) → Bool} (hnx : NxOk kn nx T) {fin : σ → AS → Bool} {n i : Nat} (hi : i < L.length) {K : σ}
    (hrun : runP kn nx T (atP L) g (finD kn Es fin) n i K = true)
    {ρ r0 : Nat → Nat} {s0 s : S} {m : Nat} (En : Env R T ρ) (hs : Sat R T ρ s0.sp (atP L i).A s) (hF : Fr R s0.sp s0 ρ) (hK : (kn K).ok r0 (tagρ ρ s.f))
    (hfin : ∀ K' A' e j s', j < m → fin K' A' = true → g A' = none → e ∈ Es → A'.pc = e.2.pc → (nextK T (kn K') A').ok r0 s'.m.ram →
      At R e.1 s0 (fun _ => True) e.2 s' → Ok j s') : Ok m s := by
  have hpl : ∀ q, q < L.length → (atP L q).plain = true := fun q hq => (Bool.and_eq_true_iff.1 (hc.ok _ (atP_mem hq)).1).1
  have hP : ∀ q, q < L.length → (atP L q).Ok R T := fun q hq => ⟨(hc.ok _ (atP_mem hq)).2, hpl q hq⟩
  have hL : ∀ q, q < L.length → ∀ A, Tr.Mem (atP L q).t A → leafOk T L g Es A = true := fun q hq A hA =>
    Tr.all_ok hA (Bool.and_eq_true_iff.1 (hc.ok _ (atP_mem hq)).1).2
  have hp := hpl i hi
  simp only [Piece.plain, Bool.and_eq_true] at hp
  refine runP_ok hnx (fun q hq => List.all_eq_true.1 hC _ (atP_mem hq)) hP hc.self (fun q hq A hA => ?_) n i hi hrun (En.tag s.f) (hs.tag hp.2.1 hp.2.2.1 hp.2.2.2) (hF.toFr2 s.f) hK ?_
  · have h := hL q hq A hA
    simp only [leafOk, Bool.and_eq_true] at h
    refine ⟨h.1, fun j hj => ?_⟩
    have h2 := h.2
    rw [hj] at h2; exact blt_iff.1 h2
  · intro K' A' ρ' s' j hj ⟨q, hq, hA⟩ hf hg En' hs' hF' hK'
    have h := hL q hq A' hA
    simp only [leafOk, hg, Bool.and_eq_true] at h
    have h2 := h.2
    unfold finOk at h2; unfold finD at hf
    split at h2
    · rename_i e he0
      rw [he0] at hf
      simp only [Bool.and_eq_true] at h2 hf
      have he : e ∈ Es := List.mem_of_find?_eq_some he0
      have hpc : A'.pc = e.2.pc := Nat.eq_of_beq_eq_true (List.find?_some (p := fun e : Nat × AS => Nat.beq A'.pc e.2.pc) he0)
      obtain ⟨E1, S1⟩ := link_okP (linkS_P (hc.ends e he) h2.1) h2.2 (hs'.clip hK' hf.1)
      have h3 := List.all_eq_true.1 hEs e he
      simp only [Bool.and_eq_true] at h3
      have ag := untag_agree (snap R s0) (reb R ρ' s'.m.ram)
      have S2 := S1.ren ag h3.2.1 h3.1 (f := e.2.f) (fun r => noE_den (allF_ok h3.2.2 r) (S1.f r))
      exact hfin K' A' e j s' hj hf.2 hg he hpc (nextK_ok hK' hs')
        ⟨_, ⟨fun a ha => (ag a (Nat.lt_trans ha (by decide))).trans (E1.rom a ha), E1.stk⟩, S2, (hF'.reb hs').toFr, trivial⟩
    · cases h2
end DK
