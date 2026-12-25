/-
  The 6502 core only knows its bus through the operations of `Bus`.  So if two buses are related, and
  every bus operation keeps them related, a step of the core keeps them related too, and the
  registers stay equal.

  `bad` is a way out for the second bus: once it is bad it stays bad, and nothing more is claimed.  Use: the second bus
  is one that stops when a byte is used that the claim does not want to depend on.
-/
import NesLean.Cpu
set_option linter.unusedSectionVars false
namespace NES

/-- a property of the bus that no operation destroys -/
structure Keeps {γ : Type} [Bus γ] (bad : γ → Prop) : Prop where
  tick   : ∀ c, bad c → bad (Bus.tick c)
  readFx : ∀ c a, bad c → bad (Bus.readFx c a)
  idleFx : ∀ c a, bad c → bad (Bus.idleFx c a)
  poke   : ∀ c a v, bad c → bad (Bus.poke c a v)
  poke2  : ∀ c a v, bad c → bad (Bus.poke2 c a v)
  stop   : ∀ c v, bad c → bad (Bus.stop c v)

namespace Keeps
variable {γ : Type} [Bus γ] {bad : γ → Prop} (K : Keeps bad)
include K
open Core

theorem read (s : Core γ) (a : UInt16) (h : bad s.bus) : bad (s.read a).2.bus := K.readFx _ _ (K.tick _ h)
theorem idle (s : Core γ) (a : UInt16) (h : bad s.bus) : bad (s.idle a).bus := K.idleFx _ _ (K.tick _ h)
theorem write (s : Core γ) (a : UInt16) (v : UInt8) (h : bad s.bus) : bad (s.write a v).bus := K.poke _ _ _ (K.tick _ h)
theorem write2 (s : Core γ) (a : UInt16) (v : UInt8) (h : bad s.bus) : bad (s.write2 a v).bus := K.poke2 _ _ _ (K.tick _ h)
theorem fetch (s : Core γ) (h : bad s.bus) : bad s.fetch.2.bus := K.read s _ h
theorem push (s : Core γ) (v : UInt8) (h : bad s.bus) : bad (s.push v).bus := K.write s _ _ h
theorem pop (s : Core γ) (h : bad s.bus) : bad s.pop.2.bus := K.read { s with s := s.s + 1 } _ h
theorem fetch16 (s : Core γ) (h : bad s.bus) : bad s.fetch16.2.bus := K.fetch _ (K.fetch _ h)
theorem zpIdx (s : Core γ) (i : UInt8) (h : bad s.bus) : bad (s.zpIdx i).2.bus := K.idle _ _ (K.fetch _ h)
theorem index (s : Core γ) (x l i : UInt8) (w : Bool) (h : bad s.bus) : bad (s.index x l i w).2.bus := by
  unfold Core.index; dsimp only; split
  · exact K.idle _ _ h
  · exact h
theorem ea (s : Core γ) (m : Mode) (w : Bool) (h : bad s.bus) : bad (s.ea m w).2.bus := by
  cases m
  · exact h
  · exact K.fetch _ h
  · exact K.zpIdx _ _ h
  · exact K.zpIdx _ _ h
  · exact K.fetch16 _ h
  · exact K.index _ _ _ _ _ (K.fetch _ (K.fetch _ h))
  · exact K.index _ _ _ _ _ (K.fetch _ (K.fetch _ h))
  · exact K.read _ _ (K.read _ _ (K.idle _ _ (K.fetch _ h)))
  · exact K.index _ _ _ _ _ (K.read _ _ (K.read _ _ (K.fetch _ h)))
theorem rdOp (s : Core γ) (o : RdOp) (v : UInt8) (h : bad s.bus) : bad (s.rdOp o v).bus := by cases o <;> exact h
theorem imOp (s : Core γ) (o : ImOp) (h : bad s.bus) : bad (s.imOp o).bus := by cases o <;> exact h
theorem branch (s : Core γ) (t : Bool) (h : bad s.bus) : bad (s.branch t).bus := by
  unfold Core.branch; dsimp only; split
  · split
    · exact K.idle _ _ (K.idle _ _ (K.fetch _ h))
    · exact K.idle _ _ (K.fetch _ h)
  · exact K.fetch _ h

theorem exec (s : Core γ) (op : UInt8) (h : bad s.bus) : bad (s.exec op).bus := by
  unfold Core.exec
  split
  · exact K.rdOp _ _ _ (K.read _ _ (K.ea _ _ _ h))
  · exact K.write _ _ _ (K.ea _ _ _ h)
  · exact K.write2 { ((Core.write _ _ _) : Core γ) with p := _ } _ _ (K.write _ _ _ (K.read _ _ (K.ea _ _ _ h)))
  · exact K.idle _ _ h
  · exact K.imOp _ _ (K.idle _ _ h)
  · exact K.branch _ _ h
  · exact K.fetch16 _ h
  · exact K.read _ _ (K.read _ _ (K.fetch16 _ h))
  · exact K.read _ _ (K.push _ _ (K.push _ _ (K.idle _ _ (K.fetch _ h))))
  · exact K.idle _ _ (K.pop _ (K.pop _ (K.idle _ _ (K.idle _ _ h))))
  · exact K.pop _ (K.pop _ (K.pop _ (K.idle _ _ (K.idle _ _ h))))
  · exact K.push _ _ (K.idle _ _ h)
  · exact K.push _ _ (K.idle _ _ h)
  · exact K.pop _ (K.idle _ _ (K.idle _ _ h))
  · exact K.pop _ (K.idle _ _ (K.idle _ _ h))
  · exact K.stop _ _ h

theorem step (s : Core γ) (h : bad s.bus) : bad s.step.bus := by
  unfold Core.step; dsimp only
  refine K.exec _ _ ?_
  exact K.fetch _ h
theorem nmi (s : Core γ) (h : bad s.bus) : bad s.nmi.bus := by
  unfold Core.nmi
  dsimp only
  refine K.read _ _ ?_
  refine K.read _ _ ?_
  refine K.push _ _ ?_
  refine K.push _ _ ?_
  refine K.push _ _ ?_
  exact K.idle _ _ (K.idle _ _ h)
end Keeps

/-! ### Two buses -/

/-- every operation of the bus keeps `R`, and both show the same value, or the second bus is bad afterwards -/
structure Sim {β γ : Type} [Bus β] [Bus γ] (R : β → γ → Prop) (bad : γ → Prop) : Prop where
  keeps  : Keeps bad
  tick   : ∀ b c, R b c → R (Bus.tick b) (Bus.tick c) ∨ bad (Bus.tick c)
  readFx : ∀ b c a, R b c → (Bus.peek b a = Bus.peek c a ∧ R (Bus.readFx b a) (Bus.readFx c a)) ∨ bad (Bus.readFx c a)
  idleFx : ∀ b c a, R b c → R (Bus.idleFx b a) (Bus.idleFx c a) ∨ bad (Bus.idleFx c a)
  poke   : ∀ b c a v, R b c → R (Bus.poke b a v) (Bus.poke c a v) ∨ bad (Bus.poke c a v)
  poke2  : ∀ b c a v, R b c → R (Bus.poke2 b a v) (Bus.poke2 c a v) ∨ bad (Bus.poke2 c a v)
  stop   : ∀ b c v, R b c → R (Bus.stop b v) (Bus.stop c v) ∨ bad (Bus.stop c v)

/-- same registers, related buses -/
def Same {β γ : Type} (R : β → γ → Prop) (s : Core β) (t : Core γ) : Prop :=
  R s.bus t.bus ∧ s = { t with bus := s.bus }

namespace Sim
variable {β γ : Type} [Bus β] [Bus γ] {R : β → γ → Prop} {bad : γ → Prop} (S : Sim R bad)

/-- the shape of all statements: same value and related states, or the second bus is bad -/
def Out (R : β → γ → Prop) (bad : γ → Prop) {α : Type} (p : α × Core β) (q : α × Core γ) : Prop :=
  (p.1 = q.1 ∧ Same R p.2 q.2) ∨ bad q.2.bus
def To (R : β → γ → Prop) (bad : γ → Prop) (s : Core β) (t : Core γ) : Prop := Same R s t ∨ bad t.bus

theorem Same.mk' {R : β → γ → Prop} {t : Core γ} {b : β} (h : R b t.bus) : Same R { t with bus := b } t := ⟨h, rfl⟩

include S
theorem read {s : Core β} {t : Core γ} (h : Same R s t) (a : UInt16) : Out R bad (s.read a) (t.read a) := by
  obtain ⟨h, e⟩ := h; rw [e]
  rcases S.tick _ _ h with h1 | h1
  · rcases S.readFx _ _ a h1 with ⟨h2, h3⟩ | h2
    · exact .inl ⟨h2, h3, rfl⟩
    · exact .inr h2
  · exact .inr (S.keeps.readFx _ _ h1)
theorem idle {s : Core β} {t : Core γ} (h : Same R s t) (a : UInt16) : To R bad (s.idle a) (t.idle a) := by
  obtain ⟨h, e⟩ := h; rw [e]
  rcases S.tick _ _ h with h1 | h1
  · rcases S.idleFx _ _ a h1 with h2 | h2
    · exact .inl ⟨h2, rfl⟩
    · exact .inr h2
  · exact .inr (S.keeps.idleFx _ _ h1)
theorem write {s : Core β} {t : Core γ} (h : Same R s t) (a : UInt16) (v : UInt8) : To R bad (s.write a v) (t.write a v) := by
  obtain ⟨h, e⟩ := h; rw [e]
  rcases S.tick _ _ h with h1 | h1
  · rcases S.poke _ _ a v h1 with h2 | h2
    · exact .inl ⟨h2, rfl⟩
    · exact .inr h2
  · exact .inr (S.keeps.poke _ _ _ h1)
theorem write2 {s : Core β} {t : Core γ} (h : Same R s t) (a : UInt16) (v : UInt8) : To R bad (s.write2 a v) (t.write2 a v) := by
  obtain ⟨h, e⟩ := h; rw [e]
  rcases S.tick _ _ h with h1 | h1
  · rcases S.poke2 _ _ a v h1 with h2 | h2
    · exact .inl ⟨h2, rfl⟩
    · exact .inr h2
  · exact .inr (S.keeps.poke2 _ _ _ h1)

/-- change registers, the same way on both sides -/
theorem Same.regs {R : β → γ → Prop} {s : Core β} {t : Core γ} (h : Same R s t) (a x y z p e : UInt8) (pc : UInt16) :
    Same R { a := a, x := x, y := y, s := z, p := p, early := e, pc := pc, bus := s.bus }
      { a := a, x := x, y := y, s := z, p := p, early := e, pc := pc, bus := t.bus } := ⟨h.1, rfl⟩

theorem fetch {s : Core β} {t : Core γ} (h : Same R s t) : Out R bad s.fetch t.fetch := by
  have e : s.pc = t.pc := by rw [h.2]
  unfold Core.fetch; rw [e]
  rcases S.read h t.pc with ⟨h1, h2⟩ | h1
  · refine .inl ⟨h1, h2.1, ?_⟩
    dsimp only; rw [h2.2]
  · exact .inr h1
theorem push {s : Core β} {t : Core γ} (h : Same R s t) (v : UInt8) : To R bad (s.push v) (t.push v) := by
  have e : s.s = t.s := by rw [h.2]
  unfold Core.push; rw [e]
  rcases S.write h (0x100 ||| t.s.toUInt16) v with h2 | h1
  · refine .inl ⟨h2.1, ?_⟩
    dsimp only; rw [h2.2]
  · exact .inr h1
theorem pop {s : Core β} {t : Core γ} (h : Same R s t) : Out R bad s.pop t.pop := by
  have e : s.s = t.s := by rw [h.2]
  have h' : Same R { s with s := s.s + 1 } { t with s := t.s + 1 } := ⟨h.1, by rw [h.2]⟩
  unfold Core.pop; dsimp only; rw [e] at h' ⊢
  exact S.read h' _
theorem fetch16 {s : Core β} {t : Core γ} (h : Same R s t) : Out R bad s.fetch16 t.fetch16 := by
  unfold Core.fetch16; dsimp only
  rcases S.fetch h with ⟨e1, h1⟩ | b
  · rcases S.fetch h1 with ⟨e2, h2⟩ | b
    · exact .inl ⟨by dsimp only; rw [e1, e2], h2⟩
    · exact .inr b
  · exact .inr (S.keeps.fetch _ b)
theorem zpIdx {s : Core β} {t : Core γ} (h : Same R s t) (i : UInt8) : Out R bad (s.zpIdx i) (t.zpIdx i) := by
  unfold Core.zpIdx; dsimp only
  rcases S.fetch h with ⟨e1, h1⟩ | b
  · rw [e1]
    rcases S.idle h1 t.fetch.1.toUInt16 with h2 | b
    · exact .inl ⟨rfl, h2⟩
    · exact .inr b
  · exact .inr (S.keeps.idle _ _ b)
theorem index {s : Core β} {t : Core γ} (h : Same R s t) (x l i : UInt8) (w : Bool) : Out R bad (s.index x l i w) (t.index x l i w) := by
  unfold Core.index; dsimp only; split
  · rcases S.idle h (Core.mk16 x (l + i)) with h2 | b
    · exact .inl ⟨rfl, h2⟩
    · exact .inr b
  · exact .inl ⟨rfl, h⟩
theorem ea {s : Core β} {t : Core γ} (h : Same R s t) (m : Mode) (w : Bool) : Out R bad (s.ea m w) (t.ea m w) := by
  have ex : s.x = t.x := by rw [h.2]
  have ey : s.y = t.y := by rw [h.2]
  have K := S.keeps
  cases m <;> unfold Core.ea <;> dsimp only
  · refine .inl ⟨by dsimp only; rw [h.2], h.1, by dsimp only; rw [h.2]⟩
  · rcases S.fetch h with ⟨e1, h1⟩ | b
    · exact .inl ⟨by dsimp only; rw [e1], h1⟩
    · exact .inr b
  · rw [ex]; exact S.zpIdx h _
  · rw [ey]; exact S.zpIdx h _
  · exact S.fetch16 h
  · rcases S.fetch h with ⟨e1, h1⟩ | b
    · rcases S.fetch h1 with ⟨e2, h2⟩ | b
      · rw [e1, e2, show s.fetch.2.fetch.2.x = t.fetch.2.fetch.2.x by rw [h2.2]]; exact S.index h2 _ _ _ _
      · exact .inr (K.index _ _ _ _ _ b)
    · exact .inr (K.index _ _ _ _ _ (K.fetch _ b))
  · rcases S.fetch h with ⟨e1, h1⟩ | b
    · rcases S.fetch h1 with ⟨e2, h2⟩ | b
      · rw [e1, e2, show s.fetch.2.fetch.2.y = t.fetch.2.fetch.2.y by rw [h2.2]]; exact S.index h2 _ _ _ _
      · exact .inr (K.index _ _ _ _ _ b)
    · exact .inr (K.index _ _ _ _ _ (K.fetch _ b))
  · rcases S.fetch h with ⟨e1, h1⟩ | b
    · rw [e1]
      rcases S.idle h1 t.fetch.1.toUInt16 with h2 | b
      · rw [show (s.fetch.2.idle t.fetch.1.toUInt16).x = (t.fetch.2.idle t.fetch.1.toUInt16).x by rw [h2.2]]
        rcases S.read h2 (t.fetch.1 + (t.fetch.2.idle t.fetch.1.toUInt16).x).toUInt16 with ⟨e3, h3⟩ | b
        · rcases S.read h3 (t.fetch.1 + (t.fetch.2.idle t.fetch.1.toUInt16).x + 1).toUInt16 with ⟨e4, h4⟩ | b
          · exact .inl ⟨by dsimp only; rw [e3, e4], h4⟩
          · exact .inr b
        · exact .inr (K.read _ _ b)
      · exact .inr (K.read _ _ (K.read _ _ b))
    · exact .inr (K.read _ _ (K.read _ _ (K.idle _ _ b)))
  · rcases S.fetch h with ⟨e1, h1⟩ | b
    · rw [e1]
      rcases S.read h1 t.fetch.1.toUInt16 with ⟨e2, h2⟩ | b
      · rcases S.read h2 (t.fetch.1 + 1).toUInt16 with ⟨e3, h3⟩ | b
        · rw [e2, e3, show ((s.fetch.2.read t.fetch.1.toUInt16).2.read (t.fetch.1 + 1).toUInt16).2.y =
            ((t.fetch.2.read t.fetch.1.toUInt16).2.read (t.fetch.1 + 1).toUInt16).2.y by rw [h3.2]]
          exact S.index h3 _ _ _ _
        · exact .inr (K.index _ _ _ _ _ b)
      · exact .inr (K.index _ _ _ _ _ (K.read _ _ b))
    · exact .inr (K.index _ _ _ _ _ (K.read _ _ (K.read _ _ b)))

theorem rdOp {s : Core β} {t : Core γ} (h : Same R s t) (o : RdOp) (v : UInt8) : Same R (s.rdOp o v) (t.rdOp o v) := by
  refine ⟨?_, ?_⟩
  · cases o <;> exact h.1
  · rw [h.2]; cases o <;> rfl
theorem imOp {s : Core β} {t : Core γ} (h : Same R s t) (o : ImOp) : Same R (s.imOp o) (t.imOp o) := by
  refine ⟨?_, ?_⟩
  · cases o <;> exact h.1
  · rw [h.2]; cases o <;> rfl

/-- one more bus operation after a result -/
theorem To.pop {s : Core β} {t : Core γ} (h : To R bad s t) : Out R bad s.pop t.pop := by
  rcases h with h | b
  · exact S.pop h
  · exact .inr (S.keeps.pop _ b)
theorem To.push {s : Core β} {t : Core γ} (h : To R bad s t) (v : UInt8) : To R bad (s.push v) (t.push v) := by
  rcases h with h | b
  · exact S.push h v
  · exact .inr (S.keeps.push _ _ b)
theorem To.idle {s : Core β} {t : Core γ} (h : To R bad s t) (a : UInt16) : To R bad (s.idle a) (t.idle a) := by
  rcases h with h | b
  · exact S.idle h a
  · exact .inr (S.keeps.idle _ _ b)
/-- two idle cycles that the stack instructions begin with -/
theorem idle2 {s : Core β} {t : Core γ} (h : Same R s t) :
    To R bad ((s.idle s.pc).idle (s.idle s.pc).stack) ((t.idle t.pc).idle (t.idle t.pc).stack) := by
  rw [show s.pc = t.pc by rw [h.2]]
  rcases S.idle h t.pc with h1 | b
  · rw [show (s.idle t.pc).stack = (t.idle t.pc).stack by unfold Core.stack; rw [h1.2]]
    exact S.idle h1 _
  · exact .inr (S.keeps.idle _ _ b)

theorem branch {s : Core β} {t : Core γ} (h : Same R s t) (w : Bool) : To R bad (s.branch w) (t.branch w) := by
  have K := S.keeps
  rcases S.fetch h with ⟨e1, h1⟩ | b
  · unfold Core.branch; dsimp only; rw [e1]
    split
    · rw [show s.fetch.2.pc = t.fetch.2.pc by rw [h1.2]]
      rcases S.idle h1 t.fetch.2.pc with h2 | b
      · rw [show (s.fetch.2.idle t.fetch.2.pc).pc = (t.fetch.2.idle t.fetch.2.pc).pc by rw [h2.2]]
        split
        · rcases S.idle h2 (((t.fetch.2.idle t.fetch.2.pc).pc &&& 0xFF00) |||
              (((t.fetch.2.idle t.fetch.2.pc).pc + Core.sext t.fetch.1) &&& 0xFF)) with h3 | b
          · exact .inl ⟨h3.1, by dsimp only; rw [h3.2]⟩
          · exact .inr b
        · exact .inl ⟨h2.1, by dsimp only; rw [h2.2]⟩
      · split
        · split
          · exact .inr (K.idle _ _ b)
          · exact .inr b
        · split
          · exact .inr (K.idle _ _ b)
          · exact .inr b
    · exact .inl h1
  · refine .inr ?_
    unfold Core.branch; dsimp only; split
    · split
      · exact K.idle _ _ (K.idle _ _ b)
      · exact K.idle _ _ b
    · exact b

theorem exec {s : Core β} {t : Core γ} (h : Same R s t) (op : UInt8) : To R bad (s.exec op) (t.exec op) := by
  have K := S.keeps
  unfold Core.exec
  cases decode op with
  | rd o m =>
    dsimp only
    rcases S.ea h m false with ⟨e1, h1⟩ | b
    · rw [e1]
      rcases S.read h1 (t.ea m false).1 with ⟨e2, h2⟩ | b
      · rw [e2]; exact .inl (S.rdOp h2 _ _)
      · exact .inr (K.rdOp _ _ _ b)
    · exact .inr (K.rdOp _ _ _ (K.read _ _ b))
  | st o m =>
    dsimp only
    rcases S.ea h m true with ⟨e1, h1⟩ | b
    · rw [e1]
      cases o <;> dsimp only
      · rw [show (s.ea m true).2.a = (t.ea m true).2.a by rw [h1.2]]; exact S.write h1 _ _
      · rw [show (s.ea m true).2.x = (t.ea m true).2.x by rw [h1.2]]; exact S.write h1 _ _
      · rw [show (s.ea m true).2.y = (t.ea m true).2.y by rw [h1.2]]; exact S.write h1 _ _
    · exact .inr (K.write _ _ _ b)
  | mw o m =>
    dsimp only
    rcases S.ea h m true with ⟨e1, h1⟩ | b
    · rw [e1]
      rcases S.read h1 (t.ea m true).1 with ⟨e2, h2⟩ | b
      · rw [e2]
        rcases S.write h2 (t.ea m true).1 ((t.ea m true).2.read (t.ea m true).1).1 with h3 | b
        · rw [show (((s.ea m true).2.read (t.ea m true).1).2.write (t.ea m true).1 ((t.ea m true).2.read (t.ea m true).1).1).p =
            (((t.ea m true).2.read (t.ea m true).1).2.write (t.ea m true).1 ((t.ea m true).2.read (t.ea m true).1).1).p by rw [h3.2]]
          exact S.write2 (s := { ((_ : Core β)) with p := _ }) (t := { ((_ : Core γ)) with p := _ }) ⟨h3.1, by dsimp only; rw [h3.2]⟩ _ _
        · exact .inr (K.write2 { (_ : Core γ) with p := _ } _ _ b)
      · exact .inr (K.write2 { (_ : Core γ) with p := _ } _ _ (K.write _ _ _ b))
    · exact .inr (K.write2 { (_ : Core γ) with p := _ } _ _ (K.write _ _ _ (K.read _ _ b)))
  | ac o =>
    dsimp only
    rw [show s.pc = t.pc by rw [h.2]]
    rcases S.idle h t.pc with h1 | b
    · exact .inl ⟨h1.1, by dsimp only; rw [h1.2]⟩
    · exact .inr b
  | im o =>
    dsimp only
    rw [show s.pc = t.pc by rw [h.2]]
    rcases S.idle h t.pc with h1 | b
    · exact .inl (S.imOp h1 _)
    · exact .inr (K.imOp _ _ b)
  | br mask want => dsimp only; rw [show s.p = t.p by rw [h.2]]; exact S.branch h _
  | jmp =>
    dsimp only
    rcases S.fetch16 h with ⟨e1, h1⟩ | b
    · exact .inl ⟨h1.1, by dsimp only; rw [e1, h1.2]⟩
    · exact .inr b
  | jmpi =>
    dsimp only
    rcases S.fetch16 h with ⟨e1, h1⟩ | b
    · rw [e1]
      rcases S.read h1 t.fetch16.1 with ⟨e2, h2⟩ | b
      · rcases S.read h2 ((t.fetch16.1 &&& 0xFF00) ||| ((t.fetch16.1 + 1) &&& 0xFF)) with ⟨e3, h3⟩ | b
        · exact .inl ⟨h3.1, by dsimp only; rw [e2, e3, h3.2]⟩
        · exact .inr b
      · exact .inr (K.read _ _ b)
    · exact .inr (K.read _ _ (K.read _ _ b))
  | jsr =>
    dsimp only
    rcases S.fetch h with ⟨e1, h1⟩ | b
    · rw [e1, show s.fetch.2.stack = t.fetch.2.stack by unfold Core.stack; rw [h1.2]]
      rcases S.idle h1 t.fetch.2.stack with h2 | b
      · rw [show (s.fetch.2.idle t.fetch.2.stack).pc = (t.fetch.2.idle t.fetch.2.stack).pc by rw [h2.2]]
        rcases S.push h2 (Core.hi (t.fetch.2.idle t.fetch.2.stack).pc) with h3 | b
        · generalize hs : (s.fetch.2.idle t.fetch.2.stack).push (Core.hi (t.fetch.2.idle t.fetch.2.stack).pc) = s3 at h3 ⊢
          generalize ht : (t.fetch.2.idle t.fetch.2.stack).push (Core.hi (t.fetch.2.idle t.fetch.2.stack).pc) = t3 at h3 ⊢
          rw [show s3.pc = t3.pc by rw [h3.2]]
          rcases S.push h3 (Core.lo t3.pc) with h4 | b
          · rw [show (s3.push (Core.lo t3.pc)).pc = (t3.push (Core.lo t3.pc)).pc by rw [h4.2]]
            rcases S.read h4 (t3.push (Core.lo t3.pc)).pc with ⟨e5, h5⟩ | b
            · exact .inl ⟨h5.1, by dsimp only; rw [e5, h5.2]⟩
            · exact .inr b
          · exact .inr (K.read _ _ b)
        · exact .inr (K.read _ _ (K.push _ _ b))
      · exact .inr (K.read _ _ (K.push _ _ (K.push _ _ b)))
    · exact .inr (K.read _ _ (K.push _ _ (K.push _ _ (K.idle _ _ b))))
  | rts =>
    dsimp only
    generalize hs : (s.idle s.pc).idle (s.idle s.pc).stack = s2
    generalize ht : (t.idle t.pc).idle (t.idle t.pc).stack = t2
    have h2 : To R bad s2 t2 := by rw [← hs, ← ht]; exact S.idle2 h
    rcases h2 with h2 | b
    · rcases S.pop h2 with ⟨e3, h3⟩ | b
      · rcases S.pop h3 with ⟨e4, h4⟩ | b
        · rw [e3, e4]
          rcases S.idle h4 (Core.mk16 t2.pop.2.pop.1 t2.pop.1) with h5 | b
          · exact .inl ⟨h5.1, by dsimp only; rw [h5.2]⟩
          · exact .inr b
        · exact .inr (K.idle _ _ b)
      · exact .inr (K.idle _ _ (K.pop _ b))
    · exact .inr (K.idle _ _ (K.pop _ (K.pop _ b)))
  | rti =>
    dsimp only
    generalize hs : (s.idle s.pc).idle (s.idle s.pc).stack = s2
    generalize ht : (t.idle t.pc).idle (t.idle t.pc).stack = t2
    have h2 : To R bad s2 t2 := by rw [← hs, ← ht]; exact S.idle2 h
    rcases h2 with h2 | b
    · rcases S.pop h2 with ⟨e3, h3⟩ | b
      · rcases S.pop h3 with ⟨e4, h4⟩ | b
        · rcases S.pop h4 with ⟨e5, h5⟩ | b
          · exact .inl ⟨h5.1, by dsimp only; rw [e3, e4, e5, h5.2]⟩
          · exact .inr b
        · exact .inr (K.pop _ b)
      · exact .inr (K.pop _ (K.pop _ b))
    · exact .inr (K.pop _ (K.pop _ (K.pop _ b)))
  | pha =>
    dsimp only
    rw [show s.pc = t.pc by rw [h.2], show s.a = t.a by rw [h.2]]
    exact To.push S (S.idle h _) _
  | php =>
    dsimp only
    rw [show s.pc = t.pc by rw [h.2], show s.p = t.p by rw [h.2]]
    exact To.push S (S.idle h _) _
  | pla =>
    dsimp only
    rcases To.pop S (S.idle2 h) with ⟨e, h1⟩ | b
    · exact .inl ⟨h1.1, by dsimp only; rw [e, h1.2]⟩
    · exact .inr b
  | plp =>
    dsimp only
    rcases To.pop S (S.idle2 h) with ⟨e, h1⟩ | b
    · exact .inl ⟨h1.1, by dsimp only; rw [e, h1.2]⟩
    · exact .inr b
  | no =>
    dsimp only
    rcases S.stop _ _ op h.1 with h1 | b
    · exact .inl ⟨h1, by dsimp only; rw [h.2]⟩
    · exact .inr b

/-- **A step of the core keeps related machines related.** -/
theorem step {s : Core β} {t : Core γ} (h : Same R s t) : To R bad s.step t.step := by
  have h0 : Same R { s with early := 0 } { t with early := 0 } := ⟨h.1, by rw [h.2]⟩
  unfold Core.step; dsimp only
  rcases S.fetch h0 with ⟨e, h1⟩ | b
  · rw [e]; exact S.exec h1 _
  · exact .inr (S.keeps.exec _ _ b)

/-- the same for the interrupt sequence -/
theorem nmi {s : Core β} {t : Core γ} (h : Same R s t) : To R bad s.nmi t.nmi := by
  have K := S.keeps
  unfold Core.nmi; dsimp only
  rw [show s.pc = t.pc by rw [h.2]]
  generalize hs : (s.idle t.pc).idle t.pc = s2
  generalize ht : (t.idle t.pc).idle t.pc = t2
  have h2 : To R bad s2 t2 := by rw [← hs, ← ht]; exact To.idle S (S.idle h _) _
  clear hs ht h
  rcases h2 with h2 | b
  · rw [show s2.pc = t2.pc by rw [h2.2]]
    rcases S.push h2 (Core.hi t2.pc) with h3 | b
    · generalize s2.push (Core.hi t2.pc) = s3 at h3 ⊢
      generalize t2.push (Core.hi t2.pc) = t3 at h3 ⊢
      rw [show s3.pc = t3.pc by rw [h3.2]]
      rcases S.push h3 (Core.lo t3.pc) with h4 | b
      · generalize s3.push (Core.lo t3.pc) = s4 at h4 ⊢
        generalize t3.push (Core.lo t3.pc) = t4 at h4 ⊢
        rw [show s4.p = t4.p by rw [h4.2]]
        rcases S.push h4 ((t4.p &&& 0xEF) ||| 0x20) with h5 | b
        · rcases S.read h5 0xFFFA with ⟨e6, h6⟩ | b
          · rcases S.read h6 0xFFFB with ⟨e7, h7⟩ | b
            · exact .inl ⟨h7.1, by dsimp only; rw [e6, e7, h7.2]⟩
            · exact .inr b
          · exact .inr (K.read _ _ b)
        · exact .inr (K.read _ _ (K.read _ _ b))
      · exact .inr (K.read _ _ (K.read _ _ (K.push _ _ b)))
    · exact .inr (K.read _ _ (K.read _ _ (K.push _ _ (K.push _ _ b))))
  · exact .inr (K.read _ _ (K.read _ _ (K.push _ _ (K.push _ _ (K.push _ _ b)))))
end Sim
end NES
