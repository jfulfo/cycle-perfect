/-
  A CPU on one bus simulates the same CPU on another bus.

  Nothing here mentions the Game Boy's hardware.  Given two kinds of bus, a
  relation `R` between them that every bus operation preserves as long as the
  first bus is `Ok`, one instruction preserves it too.  `Ok` may be lost but
  never regained, so it is enough to look at it at the end.
-/
import GBLean.CPU
namespace GB
open Core
set_option linter.unusedSectionVars false

/-- `R` is preserved by every bus operation whose result on the first bus is `Ok`. -/
structure Sim {α β : Type} [Bus α] [Bus β] (R : α → β → Prop) (Ok : α → Prop) : Prop where
  tickS : ∀ a, Ok (Bus.tick a) → Ok a
  tick  : ∀ a b, R a b → Ok (Bus.tick a) → R (Bus.tick a) (Bus.tick b)
  readS : ∀ a adr, Ok (Bus.readFx a adr) → Ok a
  read  : ∀ a b adr, R a b → Ok (Bus.readFx a adr) → R (Bus.readFx a adr) (Bus.readFx b adr)
  peek  : ∀ a b adr, R a b → Ok (Bus.readFx a adr) →
            Bus.peek (Bus.readFx b adr) adr = Bus.peek (Bus.readFx a adr) adr
  pokeS : ∀ a adr v, Ok (Bus.poke a adr v) → Ok a
  poke  : ∀ a b adr v, R a b → Ok (Bus.poke a adr v) → R (Bus.poke a adr v) (Bus.poke b adr v)
  iduS  : ∀ a w, Ok (Bus.idu a w) → Ok a
  idu   : ∀ a b w, R a b → Ok (Bus.idu a w) → R (Bus.idu a w) (Bus.idu b w)
  ackS  : ∀ a m, Ok (Bus.ack a m) → Ok a
  ack   : ∀ a b m, R a b → Ok (Bus.ack a m) → R (Bus.ack a m) (Bus.ack b m)
  illS  : ∀ a o, Ok (Bus.illegal a o) → Ok a
  ill   : ∀ a b o, R a b → Ok (Bus.illegal a o) → R (Bus.illegal a o) (Bus.illegal b o)
  ie    : ∀ a b, R a b → Ok a → Bus.ie b = Bus.ie a
  iflag : ∀ a b, R a b → Ok a → Bus.iflag b = Bus.iflag a
  hflag : ∀ a b, R a b → Ok a → Bus.hflag b = Bus.hflag a

/-- the same CPU registers on another bus -/
@[inline] def Core.on {α β : Type} (s : Core α) (b : β) : Core β :=
  { a := s.a, f := s.f, b := s.b, c := s.c, d := s.d, e := s.e, h := s.h, l := s.l
    ime := s.ime, halt := s.halt, sp := s.sp, pc := s.pc, bus := b }

namespace Sim
variable {α β : Type} [Bus α] [Bus β] {R : α → β → Prop} {Ok : α → Prop}

/-- `u`, computed from bus `a`, and `w`, computed from bus `b`, correspond:
if `u` is `Ok` then so was `a`, and if moreover `a` and `b` were related then
`w` is `u` on a related bus. -/
def Q (R : α → β → Prop) (Ok : α → Prop) (a : α) (b : β) (u : Core α) (w : Core β) : Prop :=
  (Ok u.bus → Ok a) ∧ (R a b → Ok u.bus → ∃ b', R u.bus b' ∧ w = u.on b')

theorem q_done (a : α) (b : β) (ra rf rb rc rd re rh rl ri rt : UInt8) (sp pc : UInt16) :
    Q R Ok a b ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, a⟩
      ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, b⟩ :=
  ⟨id, fun h _ => ⟨b, h, rfl⟩⟩

theorem q_ite {a : α} {b : β} {c : Prop} [Decidable c] {u u' : Core α} {w w' : Core β}
    (h1 : c → Q R Ok a b u w) (h2 : ¬c → Q R Ok a b u' w') :
    Q R Ok a b (if c then u else u') (if c then w else w') := by
  by_cases h : c
  · simpa only [ite_eq_left h] using h1 h
  · simpa only [ite_eq_right h] using h2 h

variable (S : Sim R Ok)
include S

theorem q_op {a a' : α} {b b' : β} {u : Core α} {w : Core β}
    (hs : Ok a' → Ok a) (hr : R a b → Ok a' → R a' b') (h : Q R Ok a' b' u w) : Q R Ok a b u w :=
  ⟨fun o => hs (h.1 o), fun r o => h.2 (hr r (h.1 o)) o⟩

theorem q_tick {a : α} {b : β} {u : Core α} {w : Core β}
    (h : Q R Ok (Bus.tick a) (Bus.tick b) u w) : Q R Ok a b u w :=
  S.q_op (S.tickS a) (S.tick a b) h
theorem q_poke (adr : UInt16) (v : UInt8) {a : α} {b : β} {u : Core α} {w : Core β}
    (h : Q R Ok (Bus.poke a adr v) (Bus.poke b adr v) u w) : Q R Ok a b u w :=
  S.q_op (S.pokeS a adr v) (S.poke a b adr v) h
theorem q_idu (x : UInt16) {a : α} {b : β} {u : Core α} {w : Core β}
    (h : Q R Ok (Bus.idu a x) (Bus.idu b x) u w) : Q R Ok a b u w :=
  S.q_op (S.iduS a x) (S.idu a b x) h
theorem q_ack (m : UInt8) {a : α} {b : β} {u : Core α} {w : Core β}
    (h : Q R Ok (Bus.ack a m) (Bus.ack b m) u w) : Q R Ok a b u w :=
  S.q_op (S.ackS a m) (S.ack a b m) h
theorem q_ill (o : UInt8) {a : α} {b : β} {u : Core α} {w : Core β}
    (h : Q R Ok (Bus.illegal a o) (Bus.illegal b o) u w) : Q R Ok a b u w :=
  S.q_op (S.illS a o) (S.ill a b o) h

/-- a read whose value goes into the rest of the instruction -/
theorem q_read (adr : UInt16) {a : α} {b : β} (k : UInt8 → Core α) (k' : UInt8 → Core β)
    (h : ∀ v, Q R Ok (Bus.readFx a adr) (Bus.readFx b adr) (k v) (k' v)) :
    Q R Ok a b (k (Bus.peek (Bus.readFx a adr) adr)) (k' (Bus.peek (Bus.readFx b adr) adr)) := by
  refine ⟨fun o => S.readS a adr ((h _).1 o), fun r o => ?_⟩
  have o' := (h _).1 o
  rw [S.peek a b adr r o']
  exact (h _).2 (S.read a b adr r o') o

/-- a value sampled from the bus -/
theorem q_val {a : α} {b : β} {τ : Type} {x y : τ} (k : τ → Core α) (k' : τ → Core β)
    (hv : R a b → Ok a → y = x) (h : ∀ v, Q R Ok a b (k v) (k' v)) :
    Q R Ok a b (k x) (k' y) := by
  refine ⟨fun o => (h _).1 o, fun r o => ?_⟩
  rw [hv r ((h _).1 o)]
  exact (h _).2 r o

end Sim
end GB
