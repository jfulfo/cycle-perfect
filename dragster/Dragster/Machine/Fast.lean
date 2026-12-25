import Dragster.Machine.Run

/-!
# Running the model concretely inside the kernel

To prove that something *can* happen, one run is enough, but it is two million instructions long.  Here the
RAM is one number and every register is forced to a literal after each instruction, so that the kernel can do
it.  `chunk_sound` turns a checked piece of such a run into `Reachable`.
-/

namespace Dragster.Fast
open Mos Atari Sym

/-- RAM cell `i` of a packed RAM. -/
def cellOf (r i : Nat) : Nat := r >>> (8 * i) % 256

/-- Put `v` into cell `c`. -/
def setCell (r c v : Nat) : Nat := r ^^^ (cellOf r c ^^^ v) <<< (8 * c)

structure PMem where
  rom : Nat
  ram : Nat
  io : Io

instance : Bus PMem where
  rd m addr :=
    match select addr with
    | .rom o => romByte m.rom o
    | .ram c => cellOf m.ram c
    | .chips => m.io addr % 256
  wr m addr v :=
    match select addr with
    | .ram c => { m with ram := setCell m.ram c v }
    | _ => m

/-! ### The packed memory behaves like the real one -/

theorem cellOf_testBit (r i j : Nat) : (cellOf r i).testBit j = (decide (j < 8) && r.testBit (8 * i + j)) := by
  unfold cellOf
  rw [show 256 = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem cellOf_lt (r i : Nat) : cellOf r i < 256 := Nat.mod_lt _ (by decide)

theorem testBit_high {v j : Nat} (hv : v < 256) (hj : 8 ≤ j) : v.testBit j = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (n := 2) (i := 8) (by decide) hj))

theorem cellOf_setCell (r c v : Nat) (hv : v < 256) : cellOf (setCell r c v) = update (cellOf r) c v := by
  funext i
  unfold update
  apply Nat.eq_of_testBit_eq
  intro j
  have hc := cellOf_lt r c
  rw [cellOf_testBit]
  unfold setCell
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_xor]
  by_cases hj : j < 8
  · by_cases hi : i = c
    · subst hi
      rw [Nat.beq_refl, cellOf_testBit]
      simp [hj]
    · rw [nbeq_false hi]
      simp only [Bool.cond_false, cellOf_testBit r i, hj, decide_true, Bool.true_and]
      by_cases hle : 8 * c ≤ 8 * i + j
      · have h8 : 8 ≤ 8 * i + j - 8 * c := by omega
        rw [testBit_high hc h8, testBit_high hv h8]; simp
      · simp [hle]
  · have h8 : 8 ≤ j := by omega
    simp only [hj, decide_false, Bool.false_and]
    cases Nat.beq i c
    · exact (testBit_high (cellOf_lt r i) h8).symm
    · exact (testBit_high hv h8).symm

def PMem.mem (m : PMem) : Mem := ⟨m.rom, cellOf m.ram, m.io⟩

theorem rd_mem (m : PMem) (a : Nat) : rd m.mem a = rd m a := by
  show (match select a with | .rom o => _ | .ram c => _ | .chips => _) =
    (match select a with | .rom o => _ | .ram c => _ | .chips => _)
  split <;> rfl

theorem wr_mem (m : PMem) (a : Nat) {v : Nat} (hv : v < 256) : wr m.mem a v = (wr m a v).mem := by
  show (match select a with | .ram c => ({ m.mem with ram := update m.mem.ram c v } : Mem) | _ => m.mem) =
    PMem.mem (match select a with | .ram c => { m with ram := setCell m.ram c v } | _ => m)
  split
  · simp only [PMem.mem, cellOf_setCell _ _ _ hv]
  · rfl

theorem wr_keeps (m : PMem) (a v : Nat) : (wr m a v).rom = m.rom ∧ (wr m a v).io = m.io := by
  show (match select a with | .ram c => { m with ram := setCell m.ram c v } | _ => m).rom = _ ∧
    (match select a with | .ram c => { m with ram := setCell m.ram c v } | _ => m).io = _
  split <;> exact ⟨rfl, rfl⟩

theorem operandAddr_mem (s : Cpu) (m : PMem) (md : Md) : operandAddr s m.mem md = operandAddr s m md := by
  cases md <;> simp only [operandAddr, rd2, rd_mem]

theorem step_mem {s : Cpu} (h : RegBytes s) {m : PMem} {t : Cpu × PMem} (he : step s m = some t) :
    step s m.mem = some (t.1, t.2.mem) ∧ t.2.rom = m.rom := by
  have hv : ∀ a, rd m a < 256 := by
    intro a
    show (match select a with | .rom o => _ | .ram c => _ | .chips => _) < 256
    split <;> exact Nat.mod_lt _ (by decide)
  have hl : ∀ x, x % 256 < 256 := fun x => Nat.mod_lt _ (by decide)
  unfold step at he ⊢
  rw [rd_mem]
  split at he
  · cases he
  · rename_i mn md _
    simp only [exec, operandAddr_mem, rd_mem] at he ⊢
    generalize operandAddr s m md = ea at he
    split at he
    · simp only [Option.map_eq_some_iff] at he
      obtain ⟨w, hw, rfl⟩ := he
      simp only [hw, Option.map_some, and_self]
    · simp only [Option.map_eq_some_iff] at he
      obtain ⟨w, hw, rfl⟩ := he
      have : w < 256 := by
        cases mn <;> simp only [execStore, reduceCtorEq] at hw <;> cases hw
        · exact h.a
        · exact h.x
        · exact h.y
      simp only [hw, Option.map_some, wr_mem _ _ this]
      exact ⟨trivial, (wr_keeps _ _ _).1⟩
    · split at he
      · simp only [Option.map_eq_some_iff] at he
        obtain ⟨w, hw, rfl⟩ := he
        simp only [hw, Option.map_some, and_self]
      · simp only [Option.map_eq_some_iff] at he
        obtain ⟨w, hw, rfl⟩ := he
        simp only [hw, Option.map_some, wr_mem _ _ (execRmw_bytes (hv _) hw)]
        exact ⟨trivial, (wr_keeps _ _ _).1⟩
    · simp only [Option.map_eq_some_iff] at he
      obtain ⟨w, hw, rfl⟩ := he
      simp only [hw, Option.map_some, and_self]
    · simp only [Option.map_eq_some_iff] at he
      obtain ⟨w, hw, rfl⟩ := he
      simp only [hw, Option.map_some, and_self]
    · cases mn <;> simp only [execOther, reduceCtorEq] at he <;> cases he <;>
        simp only [execOther, rd2, rd_mem, wr_mem _ _ (hl _), wr_mem _ _ (half_lt _), wr_mem _ _ (status_lt _),
          wr_mem _ _ h.a, (wr_keeps _ _ _).1, and_self]

/-! ### Running -/

/-- The kernel has to compute `x` before it can go on with `f`. -/
def force {α : Type} (x : Nat) (f : Nat → α) : α :=
  match x with
  | 0 => f 0
  | k + 1 => f (Nat.succ k)
def forceB {α : Type} (x : Bool) (f : Bool → α) : α :=
  match x with
  | false => f false
  | true => f true

theorem force_eq {α : Type} (x : Nat) (f : Nat → α) : force x f = f x := by cases x <;> rfl
theorem forceB_eq {α : Type} (x : Bool) (f : Bool → α) : forceB x f = f x := by cases x <;> rfl

/-- `n` instructions, then `k`. -/
def go (rom : Nat) (io : Io) (k : Cpu → Nat → Bool) : Nat → Cpu → Nat → Bool
  | 0, c, m => k c m
  | n + 1, c, m =>
    match step c (⟨rom, m, io⟩ : PMem) with
    | none => false
    | some (c, m) => force m.ram fun r => force c.a fun a => force c.x fun x => force c.y fun y =>
      force c.sp fun sp => force c.pc fun pc => forceB c.c fun fc => forceB c.z fun fz => forceB c.i fun fi =>
      forceB c.d fun fd => forceB c.v fun fv => forceB c.n fun fn =>
      go rom io k n ⟨a, x, y, sp, pc, fc, fz, fi, fd, fv, fn⟩ r

def state (c : Cpu) (r : Nat) : State := ⟨c, cellOf r⟩

theorem _root_.Dragster.Atari.Reachable.trans {rom : Nat} {s t u : State} (h : Reachable rom s t) (h' : Reachable rom t u) :
    Reachable rom s u := by
  induction h' with
  | refl => exact h
  | next io _ hn ih => exact .next io ih hn

theorem _root_.Dragster.Atari.Reachable.bytes {rom : Nat} {s t : State} (hs : s.Bytes) (h : Reachable rom s t) : t.Bytes := by
  induction h with
  | refl => exact hs
  | next io _ hn ih => exact next_bytes ih hn

theorem go_sound {rom : Nat} {io : Io} {k : Cpu → Nat → Bool} : ∀ (n : Nat) (c : Cpu) (r : Nat),
    (state c r).Bytes → go rom io k n c r = true →
    ∃ c' r', Reachable rom (state c r) (state c' r') ∧ k c' r' = true := by
  intro n
  induction n with
  | zero => intro c r _ h; exact ⟨c, r, .refl, h⟩
  | succ n ih =>
    intro c r hb h
    simp only [go] at h
    split at h
    · cases h
    · rename_i c1 m1 hs
      simp only [force_eq, forceB_eq] at h
      have hn : next rom io (state c r) = some (state c1 m1.ram) := by
        have : step c (PMem.mem ⟨rom, r, io⟩) = _ := (step_mem ⟨hb.a, hb.x, hb.y, hb.sp⟩ hs).1
        show (step c (PMem.mem ⟨rom, r, io⟩)).map _ = _
        rw [this]; rfl
      obtain ⟨c', r', h1, h2⟩ := ih c1 m1.ram (next_bytes hb hn) h
      exact ⟨c', r', (Reachable.next io .refl hn).trans h1, h2⟩

def Cpu.same (a b : Cpu) : Bool :=
  Nat.beq a.a b.a && Nat.beq a.x b.x && Nat.beq a.y b.y && Nat.beq a.sp b.sp && Nat.beq a.pc b.pc &&
  a.c == b.c && a.z == b.z && a.i == b.i && a.d == b.d && a.v == b.v && a.n == b.n

theorem Cpu.same_eq {a b : Cpu} (h : Cpu.same a b = true) : a = b := by
  simp only [Cpu.same, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  cases a; cases b
  simp only at *
  rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4,
    Nat.eq_of_beq_eq_true h5, h6, h7, h8, h9, h10, h11]

/-- `n` instructions from one literal state end in another. -/
def chunk (rom : Nat) (io : Io) (n : Nat) (c : Cpu) (r : Nat) (c' : Cpu) (r' : Nat) : Bool :=
  go rom io (fun a b => Cpu.same a c' && Nat.beq b r') n c r

/-- From the literal state on the left the literal state on the right can be reached. -/
def Runs (rom : Nat) (c : Cpu) (r : Nat) (c' : Cpu) (r' : Nat) : Prop :=
  (state c r).Bytes → Reachable rom (state c r) (state c' r')

theorem Runs.refl {rom : Nat} {c : Cpu} {r : Nat} : Runs rom c r c r := fun _ => .refl

theorem Runs.trans {rom : Nat} {c c' c'' : Cpu} {r r' r'' : Nat} (h : Runs rom c r c' r')
    (h' : Runs rom c' r' c'' r'') : Runs rom c r c'' r'' :=
  fun hb => (h hb).trans (h' ((h hb).bytes hb))

theorem chunk_sound {rom : Nat} {io : Io} {n : Nat} {c c' : Cpu} {r r' : Nat}
    (h : chunk rom io n c r c' r' = true) : Runs rom c r c' r' := by
  intro hb
  obtain ⟨c1, r1, h1, h2⟩ := go_sound n c r hb h
  rw [Bool.and_eq_true] at h2
  rw [Cpu.same_eq h2.1, Nat.eq_of_beq_eq_true h2.2] at h1
  exact h1

end Dragster.Fast
