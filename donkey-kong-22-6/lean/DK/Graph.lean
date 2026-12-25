import DK.Run
/-!
# Closed sets of symbolic states

`Cert.closed`: from every state of a certificate, every path ends in a state covered by the certificate again (or at an exit address).
Then whatever holds at the exits for `n` steps holds in all of them, by induction on the number of steps.  The states come from an
untrusted search (GenMain.lean) and are kept in a search tree by address.  `Cert.part a b` checks the `a`-th to `b`-th
state, so that a large certificate can be checked in many small modules.
-/
namespace DK

/-- all states, by address -/
def CT.flat {α} : CT (List α) → List α
  | .nil => []
  | .node l _ v r => l.flat ++ (v ++ r.flat)
theorem CT.find_flat {α} {t : CT (List α)} {a l x} (h : t.find a = some l) (hx : x ∈ l) : x ∈ t.flat := by
  induction t with
  | nil => simp [CT.find] at h
  | node lt k w r ihl ihr =>
    simp only [CT.find] at h
    simp only [CT.flat, List.mem_append]
    cases hb : Nat.beq a k
    · simp only [hb, cond] at h
      cases hl : Nat.blt a k
      · simp only [hl] at h; exact .inr (.inr (ihr h))
      · simp only [hl] at h; exact .inl (ihl h)
    · simp only [hb, cond, Option.some.injEq] at h
      subst h; exact .inr (.inl hx)

structure Cert where
  T : Nat
  d : Drive
  ex : List Nat
  ns : CT (List AS)

def Cert.exit (c : Cert) (A : AS) : Bool := c.ex.any (Nat.beq A.pc)
def Cert.mem (c : Cert) (A : AS) : Prop := ∃ l, c.ns.find A.pc = some l ∧ A ∈ l
/-- `B` is covered by the certificate -/
def Cert.covers (c : Cert) (B : AS) : Bool := match c.ns.find B.pc with
  | some l => l.any fun W => B.sub c.T W
  | none => false
def Cert.node (c : Cert) (R k : Nat) (A : AS) : Bool :=
  c.exit A || match go R c.T c.d k A with
    | some t => Tr.all c.covers k t
    | none => false
def Cert.part (c : Cert) (R k a b : Nat) : Bool := ((c.ns.flat.drop a).take (b - a)).all (c.node R k)

/-- all states of the certificate have been checked -/
def Cert.closed (c : Cert) (R k : Nat) : Prop := ∀ A, c.mem A → c.node R k A = true

theorem Cert.part_append {c : Cert} {R k a b d : Nat} (hab : a ≤ b) (hbd : b ≤ d) (h1 : c.part R k a b = true) (h2 : c.part R k b d = true) :
    c.part R k a d = true := by
  unfold Cert.part at *
  have : d - a = (b - a) + (d - b) := by omega
  rw [this, List.take_add, List.all_append, h1, List.drop_drop]
  have : a + (b - a) = b := by omega
  rw [this, h2]; rfl
theorem Cert.closed_of_part {c : Cert} {R k n : Nat} (hn : c.ns.flat.length ≤ n) (h : c.part R k 0 n = true) : c.closed R k := by
  intro A ⟨l, hl, hA⟩
  unfold Cert.part at h
  rw [List.drop_zero, Nat.sub_zero, List.take_of_length_le hn] at h
  exact List.all_eq_true.1 h _ (CT.find_flat hl hA)

theorem Cert.run {c : Cert} {R k : Nat} (hc : c.closed R k) {ρ : Nat → Nat} {b : Nat} (En : Env R c.T ρ) {n : Nat}
    (hN : IntOk R c.T ρ b c.d (fun B => c.covers B = true) n)
    (hx : ∀ A, c.mem A → c.exit A = true → ∀ s j, j ≤ n → Sat R c.T ρ b A s → Ok j s) :
    ∀ m, m ≤ n → ∀ A, c.mem A → ∀ s, Sat R c.T ρ b A s → Ok m s := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm A hA s hs
    have hk := hc A hA
    unfold Cert.node at hk
    cases he : c.exit A
    · rw [he, Bool.false_or] at hk
      split at hk
      case h_2 => cases hk
      rename_i t ht
      refine (run_ok En hN k hm hs fun A' h => Tr.all_ok h hk).2 ht ?_
      intro A' s' j hj hhit hsat
      have := Tr.all_ok hhit.mem hk
      unfold Cert.covers at this
      split at this
      case h_2 => cases this
      rename_i l hl
      obtain ⟨W, hW, hsub⟩ := List.any_eq_true.1 this
      have hpc : A'.pc = W.pc := by
        unfold AS.sub at hsub
        rw [Bool.and_eq_true] at hsub
        exact Nat.eq_of_beq_eq_true hsub.1
      exact ih j hj (by omega) W ⟨l, by rw [← hpc]; exact hl, hW⟩ s' (AS.sub_ok hsub hsat)
    · exact hx A hA he s m hm hs

/-- code that runs with the interrupt masked needs no assumption about interrupts -/
theorem intOk_masked {R T : Nat} {ρ : Nat → Nat} {b : Nat} {d : Drive} (h : d.masked = true) (q : AS → Prop) (n : Nat) : IntOk R T ρ b d q n := by
  intro h'; rw [h] at h'; cases h'

/-- the flag byte saved by the interrupt handler, in terms of the flags at its start (ghosts 11 to 17) -/
def pswE : E := let g (i hi : Nat) : V := ⟨0, hi, 0, some (.v (0x10000 + i))⟩
  ((xF.av (⟨.top, .top, .top, .top, .top, .top, .top, .top, .top, .top, .top, g 11 1, g 12 1, g 13 1, g 14 1, g 15 1, g 16 1, g 17 0x28, .top, .top⟩ : File V)).e).getD (.k 0)
end DK
