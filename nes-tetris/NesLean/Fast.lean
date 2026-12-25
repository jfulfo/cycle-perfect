/-
  A faster way to compute the replay, proved equal to the definition.

  When Tetris has finished its work it waits for the next NMI in the loop

      LDA $33 ; BEQ -4        (6 cycles, 2 steps)

  While the picture is drawn, nothing changes there but the picture position and the parity of
  the cycle, and the parity is back after 6 cycles.  So many rounds are done at once.

  Nothing here is trusted: `goF_eq` says that the result is the one of `Clocked.go`.
-/
import NesLean.Machine
import NesLean.Replay
namespace NES
open Replay

/-- the console as a clocked machine that takes one byte of buttons per picture -/
def nes : Clocked Machine UInt8 := { instr := Machine.step, due := Machine.due, latch := Machine.latch }

set_option maxRecDepth 4000 in
theorem decode_A5 : decode 0xA5 = .rd .lda .zp := by decide
set_option maxRecDepth 4000 in
theorem decode_F0 : decode 0xF0 = .br 2 2 := by decide

namespace Sys

/-- the state `k` cycles later, if only the clock moves -/
@[inline] def adv (s : Sys) (d : UInt32) (q : UInt8) : Sys := { s with pos := s.pos + d, par := s.par ^^^ q }

theorem tick_calm (s : Sys) (h : s.nmi = 0) (hp : s.pos + 3 < posDue) : s.tick = s.adv 3 1 := by
  unfold tick adv
  rw [h]
  simp only [beq_self_eq_true, ite_true, hp]

theorem adv_adv (s : Sys) (d e : UInt32) (q r : UInt8) : (s.adv d q).adv e r = s.adv (d + e) (q ^^^ r) := by
  unfold adv; simp only [UInt32.add_assoc, UInt8.xor_assoc]

theorem adv_zero (s : Sys) : s.adv 0 0 = s := by
  unfold adv; simp only [UInt32.add_zero, UInt8.xor_zero]

end Sys

/-- the game is at the start of its wait loop, and nothing can happen soon -/
structure Waits (m : Machine) : Prop where
  pc : m.pc = 0xAA37 ∨ m.pc = 0xAA4D
  a  : m.a = 0
  p  : Core.nz m.p 0 = m.p
  z  : (m.p &&& 2 == 2) = true
  i  : (m.p &&& 4 == 0) = false
  early : m.early = 1
  nmi : m.bus.nmi = 0
  vague : m.bus.vague = 0
  b0 : m.bus.peek m.pc = 0xA5
  b1 : m.bus.peek (m.pc + 1) = 0x33
  b2 : m.bus.peek (m.pc + 2) = 0xF0
  b3 : m.bus.peek (m.pc + 3) = 0xFC
  v  : m.bus.peek 0x33 = 0

def waits (m : Machine) : Bool :=
  (m.pc == 0xAA37 || m.pc == 0xAA4D) && m.a == 0 && Core.nz m.p 0 == m.p && m.p &&& 2 == 2 && !(m.p &&& 4 == 0) && m.early == 1 &&
  m.bus.nmi == 0 && m.bus.vague == 0 && m.bus.peek m.pc == 0xA5 && m.bus.peek (m.pc + 1) == 0x33 &&
  m.bus.peek (m.pc + 2) == 0xF0 && m.bus.peek (m.pc + 3) == 0xFC && m.bus.peek 0x33 == 0

theorem waits_iff (m : Machine) (h : waits m = true) : Waits m := by
  simp only [waits, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hz⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h
  exact ⟨h1, h2, h3, beq_iff_eq.2 hz, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-- `m`, waiting, after `k` rounds' worth of picture dots -/
@[inline] def after (m : Machine) (d : UInt32) : Machine := { m with bus := { m.bus with pos := m.bus.pos + d } }

theorem peek_adv (s : Sys) (d : UInt32) (q : UInt8) (a : UInt16) (h : a < 0x2000 ∨ a ≥ 0x8000) : (s.adv d q).peek a = s.peek a := by
  unfold Sys.peek
  rcases h with h | h
  · simp only [h, ite_true]; rfl
  · have : ¬ a < 0x2000 := by
      intro h'; have h1 := UInt16.lt_iff_toNat_lt.1 h'; have h2 := UInt16.le_iff_toNat_le.1 h
      change a.toNat < 8192 at h1; change 32768 ≤ a.toNat at h2; omega
    simp only [this, h, ite_true, ite_false]; rfl

theorem readFx_mem (s : Sys) (a : UInt16) (h : a < 0x2000 ∨ a ≥ 0x8000) : s.readFx a = s ∧ s.idleFx a = s := by
  unfold Sys.readFx Sys.idleFx
  rcases h with h | h
  · simp only [h, ite_true, and_self]
  · by_cases h' : a < 0x2000 <;> simp only [h, h', ite_true, ite_false, and_self]

theorem read_calm (m : Machine) (a : UInt16) (h : a < 0x2000 ∨ a ≥ 0x8000) (hn : m.bus.nmi = 0) (hp : m.bus.pos + 3 < Sys.posDue) :
    Core.read m a = (m.bus.peek a, { m with bus := m.bus.adv 3 1 }) ∧ Core.idle m a = { m with bus := m.bus.adv 3 1 } := by
  unfold Core.read Core.idle
  show (Sys.peek (Sys.tick m.bus) a, { m with bus := Sys.readFx (Sys.tick m.bus) a }) = _ ∧ { m with bus := Sys.idleFx (Sys.tick m.bus) a } = _
  rw [Sys.tick_calm _ hn hp, (readFx_mem _ a h).1, (readFx_mem _ a h).2, peek_adv _ _ _ _ h]
  exact ⟨rfl, rfl⟩

theorem pos_lt {p : UInt32} {n : Nat} (h : p.toNat + n < 81842) (k : UInt32) (hk : k.toNat ≤ n) : p + k < Sys.posDue := by
  rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add]
  show _ < 81842
  omega

/-- LDA $33 -/
theorem lda (m : Machine) (h : Waits m) (hp : m.bus.pos.toNat + 18 < 81842) :
    Machine.step m = { m with pc := m.pc + 2, early := 0, bus := m.bus.adv 9 1 } := by
  have hpc : m.pc ≥ 0x8000 ∧ m.pc + 1 ≥ 0x8000 := by rcases h.pc with e | e <;> rw [e] <;> decide
  have nt : ¬ m.bus.nmi ≥ 2 + (m.early &&& m.bus.rule) := by
    rw [h.nmi, h.early]; intro hh
    have := UInt8.le_iff_toNat_le.1 hh
    rw [UInt8.toNat_add, UInt8.toNat_and] at this
    have h2 : (1 : UInt8).toNat &&& m.bus.rule.toNat ≤ 1 := Nat.and_le_left
    change (2 + (_ &&& _)) % 256 ≤ 0 at this
    omega
  have key : Core.step m = { m with pc := m.pc + 2, early := 0, bus := m.bus.adv 9 1 } := by
    have r1 := (read_calm { m with early := 0 } m.pc (.inr hpc.1) h.nmi (pos_lt hp 3 (by decide))).1
    have r2 := (read_calm { m with early := 0, pc := m.pc + 1, bus := m.bus.adv 3 1 } (m.pc + 1) (.inr hpc.2) h.nmi
      (by rw [show (m.bus.adv 3 1).pos + 3 = m.bus.pos + 6 from UInt32.add_assoc ..]; exact pos_lt hp 6 (by decide))).1
    have r3 := (read_calm { m with early := 0, pc := m.pc + 1 + 1, bus := (m.bus.adv 3 1).adv 3 1 } 0x33 (.inl (by decide)) h.nmi
      (by rw [show ((m.bus.adv 3 1).adv 3 1).pos + 3 = m.bus.pos + 9 by
            show m.bus.pos + 3 + 3 + 3 = _; rw [UInt32.add_assoc, UInt32.add_assoc]; rfl]
          exact pos_lt hp 9 (by decide))).1
    dsimp only at r1 r2 r3
    rw [h.b0] at r1
    rw [peek_adv _ _ _ _ (.inr hpc.2), h.b1] at r2
    rw [peek_adv _ _ _ _ (.inl (by decide)), peek_adv _ _ _ _ (.inl (by decide)), h.v] at r3
    unfold Core.step Core.fetch
    dsimp only
    rw [r1]
    unfold Core.exec
    rw [decode_A5]
    dsimp only [Core.ea, Core.fetch]
    rw [r2]
    dsimp only
    rw [show (0x33 : UInt8).toUInt16 = 0x33 by decide, r3]
    dsimp only [Core.rdOp]
    rw [h.p, Sys.adv_adv, Sys.adv_adv, UInt16.add_assoc]
    have ha := h.a
    cases m; cases ha; rfl
  unfold Machine.step
  rw [ite_eq_right (by rw [h.i]; decide), ite_eq_right nt, ite_eq_left (by rw [h.vague]; rfl)]
  dsimp only
  rw [key]
  exact ite_eq_left (by show (m.bus.vague == 0) = true; rw [h.vague]; rfl)

/-- no NMI is taken when none waits -/
theorem no_nmi {m : Machine} (h : m.bus.nmi = 0) (he : m.early ≤ 1) : ¬ m.bus.nmi ≥ 2 + (m.early &&& m.bus.rule) := by
  rw [h]; intro hh
  have h1 := UInt8.le_iff_toNat_le.1 hh
  have h3 := UInt8.le_iff_toNat_le.1 he
  rw [UInt8.toNat_add, UInt8.toNat_and] at h1
  have h2 : m.early.toNat &&& m.bus.rule.toNat ≤ m.early.toNat := Nat.and_le_left
  change m.early.toNat ≤ 1 at h3
  change (2 + (_ &&& _)) % 256 ≤ 0 at h1
  omega

/-- BEQ -4, taken: together with LDA $33 one round -/
theorem round (m : Machine) (h : Waits m) (hp : m.bus.pos.toNat + 18 < 81842) :
    Machine.step (Machine.step m) = after m 18 := by
  rw [lda m h hp]
  have hpc : m.pc + 2 ≥ 0x8000 ∧ m.pc + 2 + 1 ≥ 0x8000 ∧ m.pc + 2 + 1 + 1 ≥ 0x8000 ∧
      m.pc + 2 + 1 + 1 + Core.sext 0xFC = m.pc ∧ ((m.pc ^^^ (m.pc + 2 + 1 + 1)) &&& 0xFF00 != 0) = false := by
    rcases h.pc with e | e <;> rw [e] <;> decide
  obtain ⟨c1, c2, c3, c4, c5⟩ := hpc
  have key : Core.step { m with pc := m.pc + 2, early := 0, bus := m.bus.adv 9 1 } = after m 18 := by
    have e1 : ∀ a b : UInt32, m.bus.pos + a + b = m.bus.pos + (a + b) := fun a b => UInt32.add_assoc ..
    have r1 := (read_calm { m with pc := m.pc + 2, early := 0, bus := m.bus.adv 9 1 } (m.pc + 2) (.inr c1) h.nmi
      (by rw [show (m.bus.adv 9 1).pos + 3 = m.bus.pos + 12 from e1 9 3]; exact pos_lt hp 12 (by decide))).1
    have r2 := (read_calm { m with pc := m.pc + 2 + 1, early := 0, bus := (m.bus.adv 9 1).adv 3 1 } (m.pc + 2 + 1) (.inr c2) h.nmi
      (by rw [show ((m.bus.adv 9 1).adv 3 1).pos + 3 = m.bus.pos + 15 by
            show m.bus.pos + 9 + 3 + 3 = _; rw [e1, e1]; rfl]
          exact pos_lt hp 15 (by decide))).1
    have r3 := (read_calm { m with pc := m.pc + 2 + 1 + 1, early := 0, bus := ((m.bus.adv 9 1).adv 3 1).adv 3 1 } (m.pc + 2 + 1 + 1) (.inr c3) h.nmi
      (by rw [show (((m.bus.adv 9 1).adv 3 1).adv 3 1).pos + 3 = m.bus.pos + 18 by
            show m.bus.pos + 9 + 3 + 3 + 3 = _; rw [e1, e1, e1]; rfl]
          exact pos_lt hp 18 (by decide))).2
    dsimp only at r1 r2 r3
    rw [peek_adv _ _ _ _ (.inr c1), h.b2] at r1
    rw [peek_adv _ _ _ _ (.inr c2), peek_adv _ _ _ _ (.inr c2), show m.pc + 2 + 1 = m.pc + 3 by rw [UInt16.add_assoc]; rfl, h.b3] at r2
    rw [show m.pc + 2 + 1 = m.pc + 3 by rw [UInt16.add_assoc]; rfl] at r3
    unfold Core.step Core.fetch
    dsimp only
    rw [r1]
    unfold Core.exec
    rw [decode_F0]
    dsimp only [Core.branch, Core.fetch]
    rw [show m.pc + 2 + 1 = m.pc + 3 by rw [UInt16.add_assoc]; rfl, r2]
    dsimp only
    rw [h.z, ite_eq_left rfl, r3]
    rw [show m.pc + 2 + 1 = m.pc + 3 by rw [UInt16.add_assoc]; rfl] at c4 c5
    dsimp only
    rw [c4, c5]
    rw [ite_eq_right (by decide)]
    rw [Sys.adv_adv, Sys.adv_adv, Sys.adv_adv]
    have he := h.early
    unfold after Sys.adv
    simp only [show (9 + (3 + (3 + 3)) : UInt32) = 18 by decide, show (1 ^^^ (1 ^^^ (1 ^^^ 1)) : UInt8) = 0 by decide, UInt8.xor_zero]
    cases m; cases he; rfl
  conv => lhs; unfold Machine.step
  rw [ite_eq_right (by show ¬ (m.p &&& 4 == 0) = true; rw [h.i]; decide),
    ite_eq_right (no_nmi (m := { m with pc := m.pc + 2, early := 0, bus := m.bus.adv 9 1 }) h.nmi (show (0 : UInt8) ≤ 1 by decide)),
    ite_eq_left (by show (m.bus.vague == 0) = true; rw [h.vague]; rfl)]
  dsimp only
  rw [key]
  exact ite_eq_left (by show (m.bus.vague == 0) = true; rw [h.vague]; rfl)

theorem after_waits (m : Machine) (h : Waits m) (d : UInt32) : Waits (after m d) := by
  have pk : ∀ a, (a < 0x2000 ∨ a ≥ 0x8000) → (after m d).bus.peek a = m.bus.peek a := by
    intro a ha
    have := peek_adv m.bus d 0 a ha
    unfold Sys.adv at this; rw [UInt8.xor_zero] at this; exact this
  have c : m.pc ≥ 0x8000 ∧ m.pc + 1 ≥ 0x8000 ∧ m.pc + 2 ≥ 0x8000 ∧ m.pc + 3 ≥ 0x8000 := by
    rcases h.pc with e | e <;> rw [e] <;> decide
  exact { pc := h.pc, a := h.a, p := h.p, z := h.z, i := h.i, early := h.early, nmi := h.nmi, vague := h.vague
          b0 := (pk _ (.inr c.1)).trans h.b0, b1 := (pk _ (.inr c.2.1)).trans h.b1
          b2 := (pk _ (.inr c.2.2.1)).trans h.b2, b3 := (pk _ (.inr c.2.2.2)).trans h.b3
          v := (pk _ (.inl (by decide))).trans h.v }

/-- `g` looks at nothing that changes in the wait loop: PC, `early`, the position in the picture, the parity -/
def Blind {α : Type} (g : Machine → α) : Prop := ∀ (m : Machine) (pc : UInt16) (e : UInt8) (d : UInt32) (q : UInt8),
  g { m with pc := pc, early := e, bus := m.bus.adv d q } = g m

theorem blind_const {α : Type} (x : α) : Blind (fun _ => x) := fun _ _ _ _ _ => rfl

section Go
variable (ok : Machine → Bool) (mask : Machine → Nat)

theorem go_step {k : Nat} {s : Machine} {acc : Nat} (h1 : ok s = true) (h2 : ¬ Machine.due s = true) :
    nes.go ok mask (k + 1) s acc = nes.go ok mask k (Machine.step s) (acc ||| mask s) := by
  conv => lhs; unfold Clocked.go
  rw [ite_eq_left h1]; dsimp only; exact ite_eq_right h2

theorem or_same (a b : Nat) : a ||| b ||| b = a ||| b := by rw [Nat.or_assoc, Nat.or_self]

theorem blind_after {α : Type} {g : Machine → α} (hg : Blind g) (m : Machine) (d : UInt32) : g (after m d) = g m := by
  have := hg m m.pc m.early d 0
  unfold Sys.adv at this; rw [UInt8.xor_zero] at this; exact this

/-- `n` rounds, seen by `go` -/
theorem go_rounds (hok : Blind ok) (hmask : Blind mask) : ∀ (n k : Nat) (s : Machine) (acc : Nat),
    Waits s → s.bus.pos.toNat + 18 * n < 81842 → ¬ Machine.due s = true → ok s = true →
    nes.go ok mask (k + 2 * n) s (acc ||| mask s) = nes.go ok mask k (after s (18 * UInt32.ofNat n)) (acc ||| mask s) := by
  intro n
  induction n with
  | zero =>
    intro k s acc _ _ _ _
    rw [show after s (18 * UInt32.ofNat 0) = s by
      unfold after; rw [show (18 * UInt32.ofNat 0) = 0 by decide, UInt32.add_zero]]; rfl
  | succ n ih =>
    intro k s acc h hp hd h1
    have hp18 : s.bus.pos.toNat + 18 < 81842 := by omega
    have l := lda s h hp18
    have ok2 : ok (Machine.step s) = true := by rw [l, hok]; exact h1
    have mk2 : mask (Machine.step s) = mask s := by rw [l, hmask]
    have du2 : ¬ Machine.due (Machine.step s) = true := by rw [l]; exact hd
    rw [show k + 2 * (n + 1) = (k + 2 * n) + 1 + 1 by omega, go_step ok mask h1 hd, go_step ok mask ok2 du2, round s h hp18, mk2,
      or_same, or_same]
    have := ih k (after s 18) acc (after_waits s h 18) (by
        show (s.bus.pos + 18).toNat + _ < _
        rw [UInt32.toNat_add]; show (_ + 18) % 4294967296 + _ < _; omega) hd ((blind_after hok s 18).trans h1)
    rw [blind_after hmask] at this
    rw [this]; congr 1
    unfold after; dsimp only
    rw [UInt32.add_assoc]; congr 3
    apply UInt32.toNat_inj.1
    rw [UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_mul, UInt32.toNat_ofNat', UInt32.toNat_ofNat']
    show (18 + 18 * (n % 4294967296) % 4294967296) % 4294967296 = 18 * ((n + 1) % 4294967296) % 4294967296
    omega

/-- how many rounds can be done at once -/
@[inline] def roundsOf (k : Nat) (m : Machine) : Nat :=
  if m.pc == 0xAA37 || m.pc == 0xAA4D then
    if waits m && m.bus.pos < 81842 then min ((81841 - m.bus.pos.toNat) / 18) (k / 2) else 0
  else 0

/-- `Clocked.go nes`, with the wait loop done in jumps -/
@[specialize] def goF (k : Nat) (s : Machine) (acc : Nat) : Option (Machine × Nat) :=
  match k with
  | 0 => none
  | k + 1 =>
    if ok s then
      let acc := acc ||| mask s
      if Machine.due s then some (s, acc)
      else
        let n := roundsOf (k + 1) s
        if n = 0 then goF k (Machine.step s) acc
        else goF (k + 1 - 2 * n) (after s (18 * UInt32.ofNat n)) acc
    else none
termination_by k
decreasing_by all_goals omega

theorem goF_eq (hok : Blind ok) (hmask : Blind mask) (k : Nat) (s : Machine) (acc : Nat) :
    goF ok mask k s acc = nes.go ok mask k s acc := by
  induction k using Nat.strongRecOn generalizing s acc with
  | ind k ih =>
    unfold goF
    split
    · rfl
    next k =>
    by_cases h1 : ok s = true
    · by_cases h2 : Machine.due s = true
      · conv => rhs; unfold Clocked.go
        rw [ite_eq_left h1, ite_eq_left h1]; dsimp only
        rw [ite_eq_left h2]; exact (ite_eq_left h2).symm
      · rw [ite_eq_left h1]; dsimp only
        rw [ite_eq_right h2]
        by_cases hn : roundsOf (k + 1) s = 0
        · rw [ite_eq_left hn, go_step ok mask h1 h2]; exact ih k (by omega) _ _
        · rw [ite_eq_right hn]
          generalize hN : roundsOf (k + 1) s = n at hn ⊢
          unfold roundsOf at hN
          split at hN
          case isFalse => exact absurd hN.symm hn
          split at hN
          case isFalse => exact absurd hN.symm hn
          next _ hw =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
          have W := waits_iff _ hw.1
          have hlt : s.bus.pos.toNat < 81842 := UInt32.lt_iff_toNat_lt.1 hw.2
          have b1 : n ≤ (81841 - s.bus.pos.toNat) / 18 := by omega
          have b2 : 2 * n ≤ k + 1 := by omega
          rw [ih _ (by omega)]
          have g := go_rounds ok mask hok hmask n (k + 1 - 2 * n) s acc W (by omega) h2 h1
          rw [show k + 1 - 2 * n + 2 * n = k + 1 by omega] at g
          rw [← g]
          conv => lhs; unfold Clocked.go
          conv => rhs; unfold Clocked.go
          simp only [or_same]
    · conv => rhs; unfold Clocked.go
      rw [ite_eq_right h1, ite_eq_right h1]

/-- `Clocked.frames nes`, faster -/
@[specialize] def framesF (fuel : Nat) : List UInt8 → Machine → Nat → Option (Machine × Nat)
  | [], s, acc => some (s, acc)
  | i :: is, s, acc =>
    if Machine.due s then
      match goF ok mask fuel (Machine.latch s i) acc with
      | some (s', acc') => framesF fuel is s' acc'
      | none => none
    else none

theorem framesF_eq (hok : Blind ok) (hmask : Blind mask) (fuel : Nat) (is : List UInt8) (s : Machine) (acc : Nat) :
    framesF ok mask fuel is s acc = nes.frames ok mask fuel is s acc := by
  induction is generalizing s acc with
  | nil => rfl
  | cons i is ih =>
    unfold framesF Clocked.frames
    rw [goF_eq ok mask hok hmask]
    show (if Machine.due s = true then _ else _) = (if Machine.due s = true then _ else _)
    split
    · rw [show nes.latch s i = Machine.latch s i from rfl]
      cases nes.go ok mask fuel (Machine.latch s i) acc with
      | none => rfl
      | some r => exact ih _ _
    · rfl
end Go
end NES
