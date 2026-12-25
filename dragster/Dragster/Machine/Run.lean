import Dragster.Machine.SymSound

/-!
# From single instructions to everything that is ever reached

`Leads J s`: whatever the chips answer, execution from `s` stays inside safe, non-stuck states until it
reaches a state in `J`.  If every state in `J` again leads to `J`, everything reachable is safe
(`reachable_safe`).  `runL_sound` gets `Leads` from a symbolic run.
-/

namespace Dragster.Sym
open Mos Atari

inductive Leads (rom : Nat) (Safe J : State → Prop) : State → Prop
  | here {s : State} : J s → Leads rom Safe J s
  | step {s : State} : Safe s → (∀ io, next rom io s ≠ none) →
      (∀ io t, next rom io s = some t → Leads rom Safe J t) → Leads rom Safe J s

/-- One real instruction from every `J` state, then back to `J`. -/
def Closed (rom : Nat) (Safe J : State → Prop) : Prop :=
  ∀ s, J s → Safe s ∧ (∀ io, next rom io s ≠ none) ∧ ∀ io t, next rom io s = some t → Leads rom Safe J t

theorem reachable_safe {rom : Nat} {Safe J : State → Prop} (hJ : Closed rom Safe J) {s t : State}
    (hs : Leads rom Safe J s) (h : Reachable rom s t) : Safe t ∧ ∀ io, next rom io t ≠ none := by
  have key : Leads rom Safe J t := by
    induction h with
    | refl => exact hs
    | next io _ hn ih =>
      cases ih with
      | here hj => exact (hJ _ hj).2.2 io _ hn
      | step _ _ h3 => exact h3 io _ hn
  cases key with
  | here hj => exact ⟨(hJ _ hj).1, (hJ _ hj).2.1⟩
  | step h1 h2 _ => exact ⟨h1, h2⟩

/-! ### Bytes stay bytes -/

theorem and_lt {a b : Nat} (hb : b < 256) : a &&& b < 256 := Nat.and_lt_two_pow (n := 8) a hb
theorem or_lt {a b : Nat} (ha : a < 256) (hb : b < 256) : a ||| b < 256 := Nat.or_lt_two_pow (n := 8) ha hb
theorem xor_lt {a b : Nat} (ha : a < 256) (hb : b < 256) : a ^^^ b < 256 := Nat.xor_lt_two_pow (n := 8) ha hb
theorem addVal_lt (a b c : Nat) : addVal a b c < 256 := Nat.mod_lt _ (by decide)
theorem subVal_lt (a b c : Nat) : subVal a b c < 256 := addVal_lt ..
theorem inc_lt (a : Nat) : inc a < 256 := Nat.mod_lt _ (by decide)
theorem dec_lt (a : Nat) : dec a < 256 := Nat.mod_lt _ (by decide)
theorem shl_lt (a c : Nat) : shl a c < 256 := Nat.mod_lt _ (by decide)
theorem shr_lt {a : Nat} (c : Bool) (h : a < 256) : shr a c.toNat < 256 := by
  unfold shr; cases c <;> simp <;> omega
theorem daddVal_lt (a b c : Nat) : daddVal a b c < 256 := by
  unfold daddVal
  cases h : Nat.ble 160 (dadd a b c) with
  | true => exact Nat.mod_lt _ (by decide)
  | false =>
    have : ¬ 160 ≤ dadd a b c := fun hh => by rw [Nat.ble_eq_true_of_le hh] at h; cases h
    simp only [Bool.cond_false]; omega
theorem dsubVal_lt (a b c : Nat) : dsubVal a b c < 256 := by
  have key : ∀ (b : Bool) (x y : Nat), x < 256 → y < 256 → (bif b then x else y) < 256 := by
    intro b _ _ _ _; cases b <;> assumption
  exact key _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
theorem status_lt (r : Cpu) : r.status < 256 := by
  unfold Cpu.status
  cases r.c <;> cases r.z <;> cases r.i <;> cases r.d <;> cases r.v <;> cases r.n <;> decide

/-- The registers hold bytes. -/
structure RegBytes (r : Cpu) : Prop where
  a : r.a < 256
  x : r.x < 256
  y : r.y < 256
  sp : r.sp < 256

variable {rom : Nat} {io : Io}

theorem rd_lt {ram : Nat → Nat} (h : ∀ i, ram i < 256) (addr : Nat) :
    rd (⟨rom, ram, io⟩ : Mem) addr < 256 := by
  show (match select addr with
    | .rom o => romByte rom o
    | .ram c => ram c
    | .chips => io addr % 256) < 256
  split
  · exact Nat.mod_lt _ (by decide)
  · exact h _
  · exact Nat.mod_lt _ (by decide)

theorem wr_lt {ram : Nat → Nat} (h : ∀ i, ram i < 256) (addr : Nat) {v : Nat} (hv : v < 256) :
    ∀ i, (wr (⟨rom, ram, io⟩ : Mem) addr v).ram i < 256 := by
  intro i
  show (match select addr with
    | .ram c => (⟨rom, update ram c v, io⟩ : Mem)
    | _ => ⟨rom, ram, io⟩).ram i < 256
  split
  · rename_i c _
    simp only [update]
    cases Nat.beq i c <;> first | exact hv | exact h i
  · exact h i

macro "byte" : tactic => `(tactic| (repeat first
  | assumption
  | exact RegBytes.a ‹_› | exact RegBytes.x ‹_› | exact RegBytes.y ‹_› | exact RegBytes.sp ‹_›
  | exact addVal_lt .. | exact subVal_lt .. | exact daddVal_lt .. | exact dsubVal_lt ..
  | exact inc_lt _ | exact dec_lt _ | exact shl_lt .. | exact shr_lt false ‹_› | exact shr_lt _ ‹_›
  | exact and_lt ‹_›
  | exact or_lt (RegBytes.a ‹_›) ‹_› | exact xor_lt (RegBytes.a ‹_›) ‹_›
  | split))

theorem execRead_bytes {r t : Cpu} (h : RegBytes r) {v : Nat} (hv : v < 256) {mn : Mn}
    (he : execRead r v mn = some t) : RegBytes t := by
  cases mn <;> simp only [execRead, reduceCtorEq] at he <;> cases he <;> (try cases r.d) <;>
    constructor <;> (try simp only [Cpu.nz, Bool.cond_true, Bool.cond_false]) <;> byte

theorem execImplied_bytes {r t : Cpu} (h : RegBytes r) {mn : Mn}
    (he : execImplied r mn = some t) : RegBytes t := by
  cases mn <;> simp only [execImplied, reduceCtorEq] at he <;> cases he <;>
    constructor <;> (try simp only [Cpu.nz]) <;> byte

theorem execRmw_bytes {c : Bool} {v : Nat} (hv : v < 256) {mn : Mn} {w : Nat × Bool}
    (he : execRmw c v mn = some w) : w.1 < 256 := by
  cases mn <;> simp only [execRmw, reduceCtorEq] at he <;> cases he <;> simp only <;> byte

theorem half_lt (a : Nat) : a % 65536 / 256 < 256 := by omega

theorem execOther_bytes {r : Cpu} (h : RegBytes r) {ram : Nat → Nat} (hr : ∀ i, ram i < 256) {mn : Mn}
    {ea : Nat} {t : Cpu × Mem} (he : execOther r (⟨rom, ram, io⟩ : Mem) ea mn = some t) :
    RegBytes t.1 ∧ ∀ i, t.2.ram i < 256 := by
  have hl : ∀ x, x % 256 < 256 := fun x => Nat.mod_lt _ (by decide)
  cases mn <;> simp only [execOther, reduceCtorEq] at he <;> cases he
  · -- BRK
    refine ⟨⟨h.a, h.x, h.y, dec_lt _⟩, ?_⟩
    simp only
    rw [wr_rom ram, wr_rom]
    exact wr_lt (wr_lt (wr_lt hr _ (half_lt _)) _ (hl _)) _ (status_lt _)
  · exact ⟨⟨h.a, h.x, h.y, h.sp⟩, hr⟩
  · refine ⟨⟨h.a, h.x, h.y, dec_lt _⟩, ?_⟩
    simp only
    rw [wr_rom ram]
    exact wr_lt (wr_lt hr _ (half_lt _)) _ (hl _)
  · exact ⟨⟨h.a, h.x, h.y, dec_lt _⟩, wr_lt hr _ h.a⟩
  · exact ⟨⟨h.a, h.x, h.y, dec_lt _⟩, wr_lt hr _ (status_lt _)⟩
  · exact ⟨⟨rd_lt hr _, h.x, h.y, inc_lt _⟩, hr⟩
  · exact ⟨⟨h.a, h.x, h.y, inc_lt _⟩, hr⟩
  · exact ⟨⟨h.a, h.x, h.y, inc_lt _⟩, hr⟩
  · exact ⟨⟨h.a, h.x, h.y, inc_lt _⟩, hr⟩

theorem next_bytes {s t : State} (h : s.Bytes) (he : next rom io s = some t) : t.Bytes := by
  have hr : RegBytes s.cpu := ⟨h.a, h.x, h.y, h.sp⟩
  have pack : ∀ {u : State}, RegBytes u.cpu → (∀ i, u.ram i < 256) → u.Bytes :=
    fun hu hm => ⟨hu.a, hu.x, hu.y, hu.sp, hm⟩
  unfold next Mos.step at he
  split at he
  · cases he
  · rename_i mn md _
    have hv : ∀ a, rd (⟨rom, s.ram, io⟩ : Mem) a < 256 := rd_lt h.ram
    generalize hea : operandAddr s.cpu (⟨rom, s.ram, io⟩ : Mem) md = ea at he
    simp only [exec, hea, Option.map_eq_some_iff] at he
    obtain ⟨u, he, rfl⟩ := he
    split at he
    · simp only [Option.map_eq_some_iff] at he
      obtain ⟨w, hw, rfl⟩ := he
      have := execRead_bytes hr (hv _) hw
      exact pack ⟨this.a, this.x, this.y, this.sp⟩ h.ram
    · simp only [Option.map_eq_some_iff] at he
      obtain ⟨w, hw, rfl⟩ := he
      refine pack ⟨hr.a, hr.x, hr.y, hr.sp⟩ (wr_lt h.ram _ ?_)
      cases mn <;> simp only [execStore, reduceCtorEq] at hw <;> cases hw <;> byte
    · split at he
      · simp only [Option.map_eq_some_iff] at he
        obtain ⟨w, hw, rfl⟩ := he
        exact pack ⟨execRmw_bytes hr.a hw, hr.x, hr.y, hr.sp⟩ h.ram
      · simp only [Option.map_eq_some_iff] at he
        obtain ⟨w, hw, rfl⟩ := he
        exact pack ⟨hr.a, hr.x, hr.y, hr.sp⟩ (wr_lt h.ram _ (execRmw_bytes (hv _) hw))
    · simp only [Option.map_eq_some_iff] at he
      obtain ⟨w, hw, rfl⟩ := he
      have := execImplied_bytes hr hw
      exact pack ⟨this.a, this.x, this.y, this.sp⟩ h.ram
    · simp only [Option.map_eq_some_iff] at he
      obtain ⟨w, hw, rfl⟩ := he
      exact pack ⟨hr.a, hr.x, hr.y, hr.sp⟩ h.ram
    · have := execOther_bytes hr h.ram he
      exact pack this.1 this.2

/-! ### Symbolic runs -/

/-- The two places where the safety property says something: the finish branch, and the start of the game
logic, once per frame.  The executor refuses to run through them, so that they have to be looked at. -/
def special (pc : Nat) : Bool := Nat.beq pc 0xF39E || Nat.beq pc 0xF226

/-- Run all states of the work list to the `stop` addresses.  The first argument bounds the work. -/
def runL (rom : Nat) (stop : Nat → Bool) : Nat → List SState → List SState → Option (List SState)
  | 0, _, _ => none
  | _ + 1, [], acc => some acc
  | n + 1, σ :: work, acc =>
    bif stop σ.pc then runL rom stop n work (σ :: acc)
    else bif special σ.pc then none
    else match symStep rom σ with
      | none => none
      | some l => runL rom stop n (l ++ work) acc

/-- One instruction, then run to the next `stop` address. -/
def run (rom : Nat) (stop : Nat → Bool) (fuel : Nat) (σ : SState) : Option (List SState) :=
  match symStep rom σ with
  | none => none
  | some l => runL rom stop fuel l []

/-- Safety only says something at the special places. -/
def AtSpecialOnly (Safe : State → Prop) : Prop := ∀ s, special s.cpu.pc = false → Safe s

variable {Safe J : State → Prop} {ρ : Nat → Nat} {stop : Nat → Bool}

theorem leads_of_symStep {σ : SState} {s : State} {l : List SState} (hs : SRel ρ σ s) (hb : s.Bytes)
    (hsafe : Safe s) (he : symStep rom σ = some l)
    (hl : ∀ o, o ∈ l → ∀ t, SRel ρ o t → t.Bytes → Leads rom Safe J t) : Leads rom Safe J s := by
  refine .step hsafe (fun io => ?_) (fun io t ht => ?_)
  · obtain ⟨t, ht, _⟩ := symStep_sound hs he io
    rw [ht]; exact Option.some_ne_none _
  · obtain ⟨t', ht', o, ho, hr⟩ := symStep_sound hs he io
    rw [ht] at ht'; cases ht'
    exact hl o ho t hr (next_bytes hb ht)

theorem runL_sound (hS : AtSpecialOnly Safe) (n : Nat) : ∀ {work acc outs : List SState},
    runL rom stop n work acc = some outs →
    (∀ o, o ∈ outs → ∀ t, SRel ρ o t → t.Bytes → Leads rom Safe J t) →
    (∀ o, o ∈ acc → o ∈ outs) ∧
    ∀ σ, σ ∈ work → ∀ s, SRel ρ σ s → s.Bytes → Leads rom Safe J s := by
  induction n with
  | zero => intro _ _ _ h; cases h
  | succ n ih =>
    intro work acc outs h hout
    cases work with
    | nil => cases h; exact ⟨fun _ h => h, fun _ h => by cases h⟩
    | cons σ work =>
      simp only [runL] at h
      cases hst : stop σ.pc with
      | true =>
        rw [hst, Bool.cond_true] at h
        obtain ⟨h1, h2⟩ := ih h hout
        refine ⟨fun o ho => h1 o (List.mem_cons_of_mem _ ho), fun τ hτ s hs hb => ?_⟩
        rcases List.mem_cons.mp hτ with rfl | hτ
        · exact hout _ (h1 _ (List.mem_cons_self ..)) s hs hb
        · exact h2 _ hτ s hs hb
      | false =>
        rw [hst, Bool.cond_false] at h
        cases hfin : special σ.pc with
        | true => rw [hfin, Bool.cond_true] at h; cases h
        | false =>
          rw [hfin, Bool.cond_false] at h
          split at h
          · cases h
          · rename_i l hl
            obtain ⟨h1, h2⟩ := ih h hout
            refine ⟨h1, fun τ hτ s hs hb => ?_⟩
            rcases List.mem_cons.mp hτ with rfl | hτ
            · refine leads_of_symStep hs hb (hS s ?_) hl
                fun o ho t ht hbt => h2 o (List.mem_append.mpr (.inl ho)) t ht hbt
              rw [hs.pc]; exact hfin
            · exact h2 _ (List.mem_append.mpr (.inr hτ)) s hs hb

/-- **A symbolic run gives `Leads`.** -/
theorem run_sound (hS : AtSpecialOnly Safe) {n : Nat} {σ : SState} {s : State} {outs : List SState}
    (hs : SRel ρ σ s) (hb : s.Bytes) (h : run rom stop n σ = some outs)
    (hout : ∀ o, o ∈ outs → ∀ t, SRel ρ o t → t.Bytes → Leads rom Safe J t) :
    (∀ io, next rom io s ≠ none) ∧ (∀ io t, next rom io s = some t → Leads rom Safe J t) := by
  unfold run at h
  split at h
  · cases h
  · rename_i l hl
    refine ⟨fun io => ?_, fun io t ht => ?_⟩
    · obtain ⟨t, ht, _⟩ := symStep_sound hs hl io
      rw [ht]; exact Option.some_ne_none _
    · obtain ⟨t', ht', o, ho, hr⟩ := symStep_sound hs hl io
      rw [ht] at ht'; cases ht'
      exact (runL_sound hS n h hout).2 o ho t hr (next_bytes hb ht)

/-! ### Templates: descriptions of a program point that keep an invariant on some RAM cells -/

def vLe : V → V → Bool
  | _, none => true
  | some a, some b => a.same b
  | none, some _ => false

def E.uses (ok : Nat → Bool) : E → Bool
  | .lit _ => true
  | .cell i => ok i
  | .un _ a => a.uses ok
  | .bi _ a b => a.uses ok && b.uses ok
  | .tr _ a b c => a.uses ok && b.uses ok && c.uses ok

/-- Is this value written with literals only? -/
def vLit : V → Bool
  | none => true
  | some (.lit _) => true
  | _ => false

def memN (l : List Nat) (i : Nat) : Bool := l.any (Nat.beq i)

/-- Everything `o` describes is also described by the template `t`, and the cells `keep` are untouched. -/
def fits (keep : List Nat) (o t : SState) : Bool :=
  Nat.beq o.pc t.pc && vLe o.a t.a && vLe o.x t.x && vLe o.y t.y && vLe o.sp t.sp &&
  vLe o.c t.c && vLe o.z t.z && vLe o.d t.d && vLe o.n t.n &&
  vLit t.a && vLit t.x && vLit t.y && vLit t.sp && vLit t.c && vLit t.z && vLit t.d && vLit t.n &&
  t.cells.all (fun p => vLit p.2 && vLe (getCell o.cells p.1) (getCell t.cells p.1)) &&
  keep.all (fun i => vLe (getCell o.cells i) (some (.cell i))) &&
  t.facts.all fun f => f.1.uses (memN keep) && o.facts.any fun g => Nat.beq g.2 f.2 && g.1.same f.1

theorem vLe_rel {v w : V} {x : Nat} (h : vLe v w = true) (hr : Rel ρ v x) : Rel ρ w x := by
  cases w with
  | none => exact Rel.none _
  | some b =>
    cases v with
    | none => cases h
    | some a => rw [← E.same_eq h]; exact hr

theorem vLit_rel {σ : Nat → Nat} {v : V} {x : Nat} (h : vLit v = true) (hr : Rel ρ v x) : Rel σ v x := by
  unfold vLit at h
  split at h
  · exact Rel.none _
  · have := hr _ rfl; simp only [E.ev] at this; rw [← this]; exact Rel.lit _
  · cases h

theorem E.uses_ev {σ : Nat → Nat} {ok : Nat → Bool} (h : ∀ i, ok i = true → ρ i = σ i) :
    ∀ e : E, e.uses ok = true → e.ev ρ = e.ev σ := by
  intro e
  induction e with
  | lit n => intro _; rfl
  | cell i => intro hu; exact h i hu
  | un f a ih => intro hu; simp only [E.uses] at hu; simp only [E.ev, ih hu]
  | bi f a b iha ihb =>
    intro hu; simp only [E.uses, Bool.and_eq_true] at hu; simp only [E.ev, iha hu.1, ihb hu.2]
  | tr f a b c iha ihb ihc =>
    intro hu; simp only [E.uses, Bool.and_eq_true] at hu
    simp only [E.ev, iha hu.1.1, ihb hu.1.2, ihc hu.2]

theorem memN_mem {l : List Nat} {i : Nat} (h : memN l i = true) : i ∈ l := by
  simp only [memN, List.any_eq_true] at h
  obtain ⟨j, hj, he⟩ := h
  rw [Nat.eq_of_beq_eq_true he]; exact hj

/-- Two RAMs agree on the cells `keep`. -/
def Agree (keep : List Nat) (ρ σ : Nat → Nat) : Prop := ∀ i, i ∈ keep → σ i = ρ i

theorem getCell_none_or {cs : Cells} {i : Nat} :
    getCell cs i = some (.cell i) ∨ ∃ p, p ∈ cs ∧ p.1 = i := by
  induction cs with
  | nil => exact .inl rfl
  | cons p cs ih =>
    obtain ⟨j, v⟩ := p
    by_cases h : i = j
    · exact .inr ⟨_, List.mem_cons_self .., h.symm⟩
    · rcases ih with ih | ⟨q, hq, hi⟩
      · left; simp only [getCell, nbeq_false h, Bool.cond_false, ih]
      · exact .inr ⟨q, List.mem_cons_of_mem _ hq, hi⟩

theorem fits_sound {keep : List Nat} {o t : SState} {s : State} (h : fits keep o t = true)
    (hr : SRel ρ o s) : SRel s.ram t s ∧ Agree keep ρ s.ram := by
  simp only [fits, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpc, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩, b7⟩, b8⟩,
    hcells⟩, hkeep⟩, hfacts⟩ := h
  have hagree : Agree keep ρ s.ram := by
    intro i hi
    have := vLe_rel (List.all_eq_true.mp hkeep i hi) (hr.ram i)
    exact (this _ rfl).symm
  have r := hr.regs
  refine ⟨⟨⟨vLit_rel b1 (vLe_rel a1 r.a), vLit_rel b2 (vLe_rel a2 r.x), vLit_rel b3 (vLe_rel a3 r.y),
    vLit_rel b4 (vLe_rel a4 r.sp), vLit_rel b5 (vLe_rel a5 r.c), vLit_rel b6 (vLe_rel a6 r.z),
    vLit_rel b7 (vLe_rel a7 r.d), vLit_rel b8 (vLe_rel a8 r.n)⟩,
    hr.pc.trans (Nat.eq_of_beq_eq_true hpc), ?_, ?_⟩, hagree⟩
  · intro i
    rcases getCell_none_or (cs := t.cells) (i := i) with h | ⟨p, hp, rfl⟩
    · rw [h]; intro e he; cases he; rfl
    · have := List.all_eq_true.mp hcells p hp
      simp only [Bool.and_eq_true] at this
      have hle := vLe_rel this.2 (hr.ram p.1)
      -- the value looked up is a literal because all entries of `t.cells` are
      have hlit : vLit (getCell t.cells p.1) = true := by
        have all : ∀ q, q ∈ t.cells → vLit q.2 = true := fun q hq => by
          have := List.all_eq_true.mp hcells q hq
          simp only [Bool.and_eq_true] at this; exact this.1
        clear hcells hle this
        generalize t.cells = cs at all hp
        induction cs with
        | nil => cases hp
        | cons q cs ih =>
          obtain ⟨j, v⟩ := q
          simp only [getCell]
          cases hj : Nat.beq p.1 j with
          | true => exact all _ (List.mem_cons_self ..)
          | false =>
            rcases List.mem_cons.mp hp with rfl | hp
            · rw [Nat.beq_refl] at hj; cases hj
            · exact ih (fun q hq => all q (List.mem_cons_of_mem _ hq)) hp
      exact vLit_rel hlit hle
  · intro e n hm
    have := List.all_eq_true.mp hfacts _ hm
    simp only [Bool.and_eq_true, List.any_eq_true] at this
    obtain ⟨hu, ⟨g, hg, hn, hs⟩⟩ := this
    rw [← E.uses_ev (fun i hi => (hagree i (memN_mem hi)).symm) e hu, ← E.same_eq hs,
      ← Nat.eq_of_beq_eq_true hn]
    exact hr.facts _ _ hg

/-- From each start, every symbolic run ends in a target template. -/
def closes (rom : Nat) (stop : Nat → Bool) (fuel : Nat) (keep : List Nat) (starts targets : List SState) :
    Bool :=
  starts.all fun σ => match run rom stop fuel σ with
    | none => false
    | some outs => outs.all fun o => targets.any fun t => fits keep o t

theorem closes_sound (hS : AtSpecialOnly Safe) {fuel : Nat} {keep : List Nat} {starts targets : List SState}
    (h : closes rom stop fuel keep starts targets = true) {σ : SState} (hσ : σ ∈ starts) {s : State}
    (hs : SRel s.ram σ s) (hb : s.Bytes) (hsafe : Safe s)
    (hout : ∀ t, t ∈ targets → ∀ u, SRel u.ram t u → u.Bytes → Agree keep s.ram u.ram →
      Leads rom Safe J u) :
    Safe s ∧ (∀ io, next rom io s ≠ none) ∧ (∀ io t, next rom io s = some t → Leads rom Safe J t) := by
  have h := List.all_eq_true.mp h σ hσ
  split at h
  · cases h
  · rename_i outs hrun
    refine ⟨hsafe, run_sound hS hs hb hrun fun o ho t ht hbt => ?_⟩
    obtain ⟨tt, htt, hfit⟩ := List.any_eq_true.mp (List.all_eq_true.mp h o ho)
    obtain ⟨h1, h2⟩ := fits_sound hfit ht
    exact hout tt htt t h1 hbt h2

theorem Leads.of_step {s : State}
    (h : Safe s ∧ (∀ io, next rom io s ≠ none) ∧ (∀ io t, next rom io s = some t → Leads rom Safe J t)) :
    Leads rom Safe J s := .step h.1 h.2.1 h.2.2

end Dragster.Sym
