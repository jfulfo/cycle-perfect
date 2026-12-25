import Dragster.Machine.Run

/-!
# Specifications of pieces of the program

A `Post` says how a piece may end: where the program is, what certain RAM cells hold (as expressions in the
RAM at the start), and which conditions held.  `segOK` checks by symbolic execution that a piece can only
end in one of the listed ways, with every other cell of `keep` untouched; `seg_sound` is what that means.
-/

namespace Dragster.Sym
open Mos Atari

structure Post where
  /-- program point: only literals -/
  at_ : SState
  /-- the zero flag, if it matters -/
  z : V := none
  /-- new values of RAM cells -/
  sets : List (Nat × E) := []
  /-- cells that may hold anything afterwards -/
  any : List Nat := []
  /-- conditions on the RAM at the start -/
  needs : Facts := []

/-- The cells of `keep` that `q` does not mention. -/
def Post.same (keep : List Nat) (q : Post) : List Nat :=
  keep.filter fun i => !memN (q.sets.map Prod.fst ++ q.any) i

def Post.matches (keep : List Nat) (o : SState) (q : Post) : Bool :=
  fits (q.same keep) o q.at_ && vLe o.z q.z &&
  q.sets.all (fun p => vLe (getCell o.cells p.1) (some p.2)) &&
  q.needs.all fun f => o.facts.any fun g => Nat.beq g.2 f.2 && g.1.same f.1

/-- What a `Post` promises about the state `t`, if the RAM at the start was `ρ`. -/
structure Post.Holds (keep : List Nat) (q : Post) (ρ : Nat → Nat) (t : State) : Prop where
  at_ : SRel t.ram q.at_ t
  z : Rel ρ q.z t.cpu.z.toNat
  sets : ∀ i e, (i, e) ∈ q.sets → t.ram i = e.ev ρ
  needs : q.needs.Hold ρ
  same : Agree (q.same keep) ρ t.ram

def segOK (rom : Nat) (stop : Nat → Bool) (fuel : Nat) (keep : List Nat) (σ : SState) (posts : List Post) :
    Bool :=
  match run rom stop fuel σ with
  | none => false
  | some outs => outs.all fun o => posts.any fun q => q.matches keep o

theorem Post.matches_sound {keep : List Nat} {o : SState} {q : Post} {ρ : Nat → Nat} {t : State}
    (h : q.matches keep o = true) (hr : SRel ρ o t) : q.Holds keep ρ t := by
  simp only [Post.matches, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨g1, g2⟩ := fits_sound h1 hr
  refine ⟨g1, vLe_rel h2 hr.regs.z, fun i e hm => ?_, fun e n hm => ?_, g2⟩
  · have := vLe_rel (List.all_eq_true.mp h3 _ hm) (hr.ram i)
    exact (this _ rfl).symm
  · obtain ⟨g, hg, hs⟩ := List.any_eq_true.mp (List.all_eq_true.mp h4 _ hm)
    rw [Bool.and_eq_true] at hs
    have e1 : g.1 = e := E.same_eq hs.2
    have e2 : g.2 = n := Nat.eq_of_beq_eq_true hs.1
    rw [← e1, ← e2]
    exact hr.facts _ _ hg

/-- The conditions, as a conjunction. -/
def Needs (ρ : Nat → Nat) : Facts → Prop
  | [] => True
  | (e, n) :: l => e.ev ρ = n ∧ Needs ρ l

/-- The new cell values, as a conjunction. -/
def Sets (ρ ram : Nat → Nat) : List (Nat × E) → Prop
  | [] => True
  | (i, e) :: l => ram i = e.ev ρ ∧ Sets ρ ram l

theorem Post.Holds.needs' {keep : List Nat} {q : Post} {ρ : Nat → Nat} {t : State} (h : q.Holds keep ρ t) :
    Needs ρ q.needs := by
  have h := h.needs
  generalize q.needs = l at h
  induction l with
  | nil => trivial
  | cons a l ih => exact ⟨h _ _ (List.mem_cons_self ..), ih fun e n hm => h e n (List.mem_cons_of_mem _ hm)⟩

theorem Post.Holds.sets' {keep : List Nat} {q : Post} {ρ : Nat → Nat} {t : State} (h : q.Holds keep ρ t) :
    Sets ρ t.ram q.sets := by
  have h := h.sets
  generalize q.sets = l at h
  induction l with
  | nil => trivial
  | cons a l ih => exact ⟨h _ _ (List.mem_cons_self ..), ih fun e n hm => h e n (List.mem_cons_of_mem _ hm)⟩

/-- All one-instruction successors lead to `J`. -/
def Steps (rom : Nat) (Safe J : State → Prop) (s : State) : Prop :=
  Safe s ∧ (∀ io, next rom io s ≠ none) ∧ ∀ io t, next rom io s = some t → Leads rom Safe J t

theorem seg_steps {rom : Nat} {Safe J : State → Prop} {stop : Nat → Bool} {fuel : Nat} {keep : List Nat}
    {σ : SState} {posts : List Post} (hS : AtSpecialOnly Safe)
    (h : segOK rom stop fuel keep σ posts = true) {s : State} (hs : SRel s.ram σ s) (hb : s.Bytes)
    (hsafe : Safe s)
    (K : ∀ q, q ∈ posts → ∀ t, q.Holds keep s.ram t → t.Bytes → Leads rom Safe J t) :
    Steps rom Safe J s := by
  unfold segOK at h
  split at h
  · cases h
  · rename_i outs hrun
    refine ⟨hsafe, run_sound hS hs hb hrun fun o ho t ht hbt => ?_⟩
    obtain ⟨q, hq, hm⟩ := List.any_eq_true.mp (List.all_eq_true.mp h o ho)
    exact K q hq t (Post.matches_sound hm ht) hbt

theorem seg_sound {rom : Nat} {Safe J : State → Prop} {stop : Nat → Bool} {fuel : Nat} {keep : List Nat}
    {σ : SState} {posts : List Post} (hS : AtSpecialOnly Safe)
    (h : segOK rom stop fuel keep σ posts = true) {s : State} (hs : SRel s.ram σ s) (hb : s.Bytes)
    (hsafe : Safe s)
    (K : ∀ q, q ∈ posts → ∀ t, q.Holds keep s.ram t → t.Bytes → Leads rom Safe J t) :
    Leads rom Safe J s := Leads.of_step (seg_steps hS h hs hb hsafe K)

end Dragster.Sym
