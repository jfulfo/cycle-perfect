/-
  The proof that `Core.step` respects every simulation: one lemma per function
  of `GBLean/CPU.lean`.
-/
import GBLean.Sim
namespace GB
open Core
set_option linter.unusedSectionVars false
namespace Sim
variable {α β : Type} [Bus α] [Bus β] {R : α → β → Prop} {Ok : α → Prop}

/-- the same for two bus states only -/
def B (R : α → β → Prop) (Ok : α → Prop) (a : α) (b : β) (x : α) (y : β) : Prop :=
  (Ok x → Ok a) ∧ (R a b → Ok x → R x y)

theorem b_id (a : α) (b : β) : B R Ok a b a b := ⟨id, fun h _ => h⟩

theorem q_of {a : α} {b : β} {x : α} {y : β} (h : B R Ok a b x y)
    (ra rf rb rc rd re rh rl ri rt : UInt8) (sp pc : UInt16) :
    Q R Ok a b ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, x⟩
      ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, y⟩ :=
  ⟨h.1, fun r o => ⟨y, h.2 r o, rfl⟩⟩

theorem q_trans {a : α} {b : β} {a' : α} {b' : β} {u : Core α} {w : Core β}
    (h : B R Ok a b a' b') (k : Q R Ok a' b' u w) : Q R Ok a b u w :=
  ⟨fun o => h.1 (k.1 o), fun r o => k.2 (h.2 r (k.1 o)) o⟩

variable (S : Sim R Ok)
include S

theorem b_tick {a : α} {b : β} {x : α} {y : β} (h : B R Ok a b x y) :
    B R Ok a b (Bus.tick x) (Bus.tick y) :=
  ⟨fun o => h.1 (S.tickS _ o), fun r o => S.tick _ _ (h.2 r (S.tickS _ o)) o⟩
theorem b_read {a : α} {b : β} {x : α} {y : β} {adr : UInt16} (h : B R Ok a b x y) :
    B R Ok a b (Bus.readFx x adr) (Bus.readFx y adr) :=
  ⟨fun o => h.1 (S.readS _ _ o), fun r o => S.read _ _ _ (h.2 r (S.readS _ _ o)) o⟩
theorem b_poke {a : α} {b : β} {x : α} {y : β} {adr : UInt16} {v : UInt8} (h : B R Ok a b x y) :
    B R Ok a b (Bus.poke x adr v) (Bus.poke y adr v) :=
  ⟨fun o => h.1 (S.pokeS _ _ _ o), fun r o => S.poke _ _ _ _ (h.2 r (S.pokeS _ _ _ o)) o⟩
theorem b_idu {a : α} {b : β} {x : α} {y : β} {w : UInt16} (h : B R Ok a b x y) :
    B R Ok a b (Bus.idu x w) (Bus.idu y w) :=
  ⟨fun o => h.1 (S.iduS _ _ o), fun r o => S.idu _ _ _ (h.2 r (S.iduS _ _ o)) o⟩
theorem b_ack {a : α} {b : β} {x : α} {y : β} {m : UInt8} (h : B R Ok a b x y) :
    B R Ok a b (Bus.ack x m) (Bus.ack y m) :=
  ⟨fun o => h.1 (S.ackS _ _ o), fun r o => S.ack _ _ _ (h.2 r (S.ackS _ _ o)) o⟩
theorem b_ill {a : α} {b : β} {x : α} {y : β} {o' : UInt8} (h : B R Ok a b x y) :
    B R Ok a b (Bus.illegal x o') (Bus.illegal y o') :=
  ⟨fun o => h.1 (S.illS _ _ o), fun r o => S.ill _ _ _ (h.2 r (S.illS _ _ o)) o⟩

/-- close a goal in which both sides are the same registers over the same tower of bus operations -/
macro "tower " S:ident : tactic => `(tactic|
  (first
    | refine q_of ?_ ..
    | skip) <;>
  (repeat (first
    | exact b_id _ _
    | refine b_tick $S ?_
    | refine b_poke $S ?_
    | refine b_idu $S ?_
    | refine b_read $S ?_
    | refine b_ack $S ?_
    | refine b_ill $S ?_)))

/-! Reads whose value is passed on. -/

theorem q_readK (adr : UInt16) (k : UInt8 → Core α → Core α) (k' : UInt8 → Core β → Core β)
    (a : α) (b : β) (ra rf rb rc rd re rh rl ri rt : UInt8) (sp pc : UInt16)
    (h : ∀ v a' b', Q R Ok a' b' (k v ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, a'⟩)
      (k' v ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, b'⟩)) :
    Q R Ok a b (Core.read ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, a⟩ adr k)
      (Core.read ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, b⟩ adr k') :=
  S.q_tick (S.q_read adr
    (fun v => k v ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, Bus.readFx (Bus.tick a) adr⟩)
    (fun v => k' v ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, Bus.readFx (Bus.tick b) adr⟩)
    (fun v => h v _ _))

theorem q_immK (k : UInt8 → Core α → Core α) (k' : UInt8 → Core β → Core β)
    (a : α) (b : β) (ra rf rb rc rd re rh rl ri rt : UInt8) (sp pc : UInt16)
    (h : ∀ v a' b', Q R Ok a' b' (k v ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc + 1, a'⟩)
      (k' v ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc + 1, b'⟩)) :
    Q R Ok a b (Core.imm ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, a⟩ k)
      (Core.imm ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, b⟩ k') :=
  S.q_tick (S.q_read pc
    (fun v => k v ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc + 1, Bus.readFx (Bus.tick a) pc⟩)
    (fun v => k' v ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc + 1, Bus.readFx (Bus.tick b) pc⟩)
    (fun v => h v _ _))

theorem q_imm16K (k : UInt16 → Core α → Core α) (k' : UInt16 → Core β → Core β)
    (a : α) (b : β) (ra rf rb rc rd re rh rl ri rt : UInt8) (sp pc : UInt16)
    (h : ∀ v a' b', Q R Ok a' b' (k v ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc + 1 + 1, a'⟩)
      (k' v ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc + 1 + 1, b'⟩)) :
    Q R Ok a b (Core.imm16 ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, a⟩ k)
      (Core.imm16 ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, b⟩ k') := by
  unfold Core.imm16
  exact q_immK S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun l a' b' =>
    q_immK S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun h' a'' b'' => h _ _ _

theorem q_popK (k : UInt16 → Core α → Core α) (k' : UInt16 → Core β → Core β)
    (a : α) (b : β) (ra rf rb rc rd re rh rl ri rt : UInt8) (sp pc : UInt16)
    (h : ∀ v a' b', Q R Ok a' b' (k v ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp + 1 + 1, pc, a'⟩)
      (k' v ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp + 1 + 1, pc, b'⟩)) :
    Q R Ok a b (Core.pop ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, a⟩ k)
      (Core.pop ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, b⟩ k') := by
  unfold Core.pop
  refine q_readK S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun l a' b' => ?_
  refine q_trans (b_idu S (w := sp) (b_id _ _)) ?_
  refine q_readK S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun h' a'' b'' => ?_
  refine q_trans (b_idu S (w := sp + 1) (b_id _ _)) ?_
  exact h _ _ _

omit S in
theorem q_setR {a : α} {b : β} {x : α} {y : β} (h : B R Ok a b x y) (r v : UInt8)
    (ra rf rb rc rd re rh rl ri rt : UInt8) (sp pc : UInt16) :
    Q R Ok a b (Core.setR ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, x⟩ r v)
      (Core.setR ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, y⟩ r v) := by
  unfold Core.setR
  repeat (first | (refine q_ite (fun _ => ?_) (fun _ => ?_)) | exact q_of h _ _ _ _ _ _ _ _ _ _ _ _)

omit S in
theorem q_setRP {a : α} {b : β} {x : α} {y : β} (h : B R Ok a b x y) (p : UInt8) (v : UInt16)
    (ra rf rb rc rd re rh rl ri rt : UInt8) (sp pc : UInt16) :
    Q R Ok a b (Core.setRP ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, x⟩ p v)
      (Core.setRP ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, y⟩ p v) := by
  unfold Core.setRP
  repeat (first | (refine q_ite (fun _ => ?_) (fun _ => ?_)) | exact q_of h _ _ _ _ _ _ _ _ _ _ _ _)

omit S in
theorem q_alu {a : α} {b : β} {x : α} {y : β} (h : B R Ok a b x y) (o v : UInt8)
    (ra rf rb rc rd re rh rl ri rt : UInt8) (sp pc : UInt16) :
    Q R Ok a b (Core.alu ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, x⟩ o v)
      (Core.alu ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, y⟩ o v) := by
  unfold Core.alu
  repeat (first | (refine q_ite (fun _ => ?_) (fun _ => ?_)) | exact q_of h _ _ _ _ _ _ _ _ _ _ _ _)

/-- helper functions that only move registers or chain bus operations -/
macro "norm" : tactic => `(tactic|
  try dsimp only [Core.jrTo, Core.idle, Core.onBus, Core.wr, Core.idu, Core.push, Core.illegal, Core.bc, Core.de,
    Core.hl, Core.af, Core.setBC, Core.setDE, Core.setHL, Core.setAF, Core.getR, Core.getRP, Core.cond, Core.fZ, Core.fC])

attribute [local irreducible] Core.imm Core.imm16 Core.read Core.pop Core.setR Core.setRP Core.alu

/-- split the decoder and the conditions, follow the reads, close the rest -/
macro "sim_auto " S:ident : tactic => `(tactic|
  repeat' (first
    | (refine q_immK $S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ _ => ?_); norm)
    | (refine q_imm16K $S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ _ => ?_); norm)
    | (refine q_popK $S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ _ => ?_); norm)
    | (refine q_trans (b_tick $S (b_id _ _)) ?_; refine q_popK $S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ _ => ?_); norm)
    | (refine q_readK $S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ _ => ?_); norm)
    | (focus (refine q_setR ?_ ..; (tower $S); done))
    | (focus (refine q_setRP ?_ ..; (tower $S); done))
    | (focus (refine q_alu ?_ ..; (tower $S); done))
    | (refine q_ite (fun _ => ?_) (fun _ => ?_))
    | (focus ((tower $S); done))))

/-- HL is stepped after an access: `(HL+)` and `(HL-)` -/
theorem q_hlStep {a : α} {b : β} {u : Core α} {w : Core β} (h : Q R Ok a b u w) (x y : UInt16) :
    Q R Ok a b ((u.idu x).setHL y) ((w.idu x).setHL y) := by
  refine ⟨fun o => h.1 (S.iduS _ _ o), fun r o => ?_⟩
  obtain ⟨b', h1, h2⟩ := h.2 r (S.iduS _ _ o)
  exact ⟨Bus.idu b' x, S.idu _ _ _ h1 o, by rw [h2]; rfl⟩

theorem q_exec0 (op : UInt8) (a : α) (b : β) (ra rf rb rc rd re rh rl ri rt : UInt8) (sp pc : UInt16) :
    Q R Ok a b (Core.exec0 ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, a⟩ op)
      (Core.exec0 ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, b⟩ op) := by
  unfold Core.exec0
  norm
  sim_auto S
  refine q_hlStep S (Sim.q_ite (fun _ => ?_) (fun _ => ?_)) _ _
  all_goals sim_auto S
  done

theorem q_doHalt (a : α) (b : β) (ra rf rb rc rd re rh rl ri rt : UInt8) (sp pc : UInt16) :
    Q R Ok a b (Core.doHalt ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, a⟩)
      (Core.doHalt ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, b⟩) := by
  unfold Core.doHalt
  norm
  refine q_val S (x := (Bus.ie a, Bus.iflag a)) (y := (Bus.ie b, Bus.iflag b))
    (fun e => if e.1 &&& e.2 &&& 0x1F == 0 || ri == 1 then _ else if ri == 2 then _ else _)
    (fun e => if e.1 &&& e.2 &&& 0x1F == 0 || ri == 1 then _ else if ri == 2 then _ else _)
    (fun r o => by rw [S.ie a b r o, S.iflag a b r o]) fun e => ?_
  sim_auto S

theorem q_execLd (op : UInt8) (a : α) (b : β) (ra rf rb rc rd re rh rl ri rt : UInt8) (sp pc : UInt16) :
    Q R Ok a b (Core.execLd ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, a⟩ op)
      (Core.execLd ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, b⟩ op) := by
  unfold Core.execLd
  norm
  refine q_ite (fun _ => q_ite (fun _ => q_doHalt S _ _ _ _ _ _ _ _ _ _ _ _ _ _) fun _ => ?_) fun _ => ?_
  all_goals sim_auto S

theorem q_execAlu (op : UInt8) (a : α) (b : β) (ra rf rb rc rd re rh rl ri rt : UInt8) (sp pc : UInt16) :
    Q R Ok a b (Core.execAlu ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, a⟩ op)
      (Core.execAlu ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, b⟩ op) := by
  unfold Core.execAlu
  norm
  sim_auto S

theorem q_execCB (op : UInt8) (a : α) (b : β) (ra rf rb rc rd re rh rl ri rt : UInt8) (sp pc : UInt16) :
    Q R Ok a b (Core.execCB ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, a⟩ op)
      (Core.execCB ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, b⟩ op) := by
  unfold Core.execCB
  norm
  sim_auto S
  all_goals norm
  done

theorem q_execC (op : UInt8) (a : α) (b : β) (ra rf rb rc rd re rh rl ri rt : UInt8) (sp pc : UInt16) :
    Q R Ok a b (Core.execC ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, a⟩ op)
      (Core.execC ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, b⟩ op) := by
  unfold Core.execC
  norm
  repeat' (first
    | exact q_execCB S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | (focus (sim_auto S; done))
    | (refine q_ite (fun _ => ?_) (fun _ => ?_))
    | (refine q_immK S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ _ => ?_)))
  all_goals norm
  done

theorem q_exec (op : UInt8) (a : α) (b : β) (ra rf rb rc rd re rh rl ri rt : UInt8) (sp pc : UInt16) :
    Q R Ok a b (Core.exec ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, a⟩ op)
      (Core.exec ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, b⟩ op) := by
  unfold Core.exec
  refine q_ite (fun _ => q_exec0 S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) fun _ => ?_
  refine q_ite (fun _ => q_execLd S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) fun _ => ?_
  exact q_ite (fun _ => q_execAlu S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) fun _ => q_execC S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

omit [Bus α] [Bus β] S in
/-- registers changed afterwards, in the same way on both sides -/
theorem q_map {a : α} {b : β} {u : Core α} {w : Core β} (h : Q R Ok a b u w)
    (f : Core α → Core α) (g : Core β → Core β) (hf : ∀ s, (f s).bus = s.bus)
    (hg : ∀ (s : Core α) (b' : β), g (s.on b') = (f s).on b') : Q R Ok a b (f u) (g w) := by
  refine ⟨fun o => h.1 (by rwa [hf] at o), fun r o => ?_⟩
  rw [hf] at o
  obtain ⟨b', h1, h2⟩ := h.2 r o
  exact ⟨b', by rwa [hf], by rw [h2, hg]⟩

theorem q_instr (a : α) (b : β) (ra rf rb rc rd re rh rl ri rt : UInt8) (sp pc : UInt16) :
    Q R Ok a b (Core.instr ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, a⟩)
      (Core.instr ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, b⟩) := by
  unfold Core.instr
  refine q_map (f := fun s => if (ri == 2) && s.ime == 2 then { s with ime := 1 } else s)
    (g := fun s => if (ri == 2) && s.ime == 2 then { s with ime := 1 } else s) ?_ ?_ ?_
  · refine S.q_tick (S.q_read pc
      (fun v => Core.exec (if rt == 2 then ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, 0, sp, pc, Bus.readFx (Bus.tick a) pc⟩
        else ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc + 1, Bus.readFx (Bus.tick a) pc⟩) v)
      (fun v => Core.exec (if rt == 2 then ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, 0, sp, pc, Bus.readFx (Bus.tick b) pc⟩
        else ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc + 1, Bus.readFx (Bus.tick b) pc⟩) v)
      (fun v => ?_))
    by_cases h : (rt == 2) = true
    · simp only [h, ite_true]; exact q_exec S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · simp only [h]; exact q_exec S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · intro s; split <;> rfl
  · intro s b'
    by_cases h : ((ri == 2) && s.ime == 2) = true
    all_goals simp [Core.on, h]

/-- the vector an interrupt goes to, and the flag it clears -/
def vecOf (pend : UInt8) : UInt8 × UInt16 :=
  if pend &&& 1 != 0 then (1, 0x40)
  else if pend &&& 2 != 0 then (2, 0x48)
  else if pend &&& 4 != 0 then (4, 0x50)
  else if pend &&& 8 != 0 then (8, 0x58)
  else if pend &&& 16 != 0 then (16, 0x60)
  else (0, 0)

theorem q_dispatch (a : α) (b : β) (ra rf rb rc rd re rh rl ri rt : UInt8) (sp pc : UInt16) :
    Q R Ok a b (Core.dispatch ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, a⟩)
      (Core.dispatch ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, b⟩) := by
  -- the bus after the first push, and after the second
  let x1 (γ : Type) [Bus γ] (u : γ) : γ := Bus.poke (Bus.tick (Bus.idu (Bus.tick (Bus.tick u)) sp)) (sp - 1) (hi pc)
  let x2 (γ : Type) [Bus γ] (u : γ) : γ := Bus.poke (Bus.tick (Bus.idu u (sp - 1))) (sp - 1 - 1) (lo pc)
  have h1 : B R Ok a b (x1 α a) (x1 β b) := by tower S
  have h2 : B R Ok (x1 α a) (x1 β b) (x2 α (x1 α a)) (x2 β (x1 β b)) := by tower S
  have hd : ∀ (γ : Type) [Bus γ] (u : γ), Core.dispatch ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, u⟩
      = ⟨ra, rf, rb, rc, rd, re, rh, rl, 0, rt, sp - 1 - 1,
          (vecOf (Bus.ie (x1 γ u) &&& Bus.iflag (x2 γ (x1 γ u)) &&& 0x1F)).2,
          Bus.tick (Bus.ack (x2 γ (x1 γ u)) (vecOf (Bus.ie (x1 γ u) &&& Bus.iflag (x2 γ (x1 γ u)) &&& 0x1F)).1)⟩ :=
    fun _ _ _ => rfl
  rw [hd, hd]
  refine q_trans h1 ?_
  refine q_val S (x := Bus.ie (x1 α a)) (y := Bus.ie (x1 β b))
    (fun e => ⟨ra, rf, rb, rc, rd, re, rh, rl, 0, rt, sp - 1 - 1, (vecOf (e &&& Bus.iflag (x2 α (x1 α a)) &&& 0x1F)).2,
      Bus.tick (Bus.ack (x2 α (x1 α a)) (vecOf (e &&& Bus.iflag (x2 α (x1 α a)) &&& 0x1F)).1)⟩)
    (fun e => ⟨ra, rf, rb, rc, rd, re, rh, rl, 0, rt, sp - 1 - 1, (vecOf (e &&& Bus.iflag (x2 β (x1 β b)) &&& 0x1F)).2,
      Bus.tick (Bus.ack (x2 β (x1 β b)) (vecOf (e &&& Bus.iflag (x2 β (x1 β b)) &&& 0x1F)).1)⟩)
    (S.ie _ _) fun e => ?_
  refine q_trans h2 ?_
  refine q_val S (x := Bus.iflag (x2 α (x1 α a))) (y := Bus.iflag (x2 β (x1 β b)))
    (fun i => ⟨ra, rf, rb, rc, rd, re, rh, rl, 0, rt, sp - 1 - 1, (vecOf (e &&& i &&& 0x1F)).2,
      Bus.tick (Bus.ack (x2 α (x1 α a)) (vecOf (e &&& i &&& 0x1F)).1)⟩)
    (fun i => ⟨ra, rf, rb, rc, rd, re, rh, rl, 0, rt, sp - 1 - 1, (vecOf (e &&& i &&& 0x1F)).2,
      Bus.tick (Bus.ack (x2 β (x1 β b)) (vecOf (e &&& i &&& 0x1F)).1)⟩)
    (S.iflag _ _) fun i => ?_
  tower S

/-- **One step of the CPU respects every simulation.** -/
theorem q_step (a : α) (b : β) (ra rf rb rc rd re rh rl ri rt : UInt8) (sp pc : UInt16) :
    Q R Ok a b (Core.step ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, a⟩)
      (Core.step ⟨ra, rf, rb, rc, rd, re, rh, rl, ri, rt, sp, pc, b⟩) := by
  unfold Core.step
  norm
  refine q_val S (x := (Bus.ie a, Bus.iflag a, Bus.hflag a)) (y := (Bus.ie b, Bus.iflag b, Bus.hflag b))
    (fun e => if rt == 1 && e.1 &&& e.2.2 &&& 0x1F == 0 then _ else
      if e.1 &&& e.2.1 &&& 0x1F != 0 && (if rt == 1 then _ else _ : Core α).ime == 1 then _ else _)
    (fun e => if rt == 1 && e.1 &&& e.2.2 &&& 0x1F == 0 then _ else
      if e.1 &&& e.2.1 &&& 0x1F != 0 && (if rt == 1 then _ else _ : Core β).ime == 1 then _ else _)
    (fun r o => by rw [S.ie a b r o, S.iflag a b r o, S.hflag a b r o]) fun e => ?_
  refine q_ite (fun _ => by tower S) fun _ => ?_
  by_cases h : (rt == 1) = true
  · simp only [h, ite_true]
    exact q_ite (fun _ => q_dispatch S _ _ _ _ _ _ _ _ _ _ _ _ _ _) fun _ => q_instr S _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · simp only [h]
    exact q_ite (fun _ => q_dispatch S _ _ _ _ _ _ _ _ _ _ _ _ _ _) fun _ => q_instr S _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- the same, for a whole CPU state -/
theorem step_sim (s : Core α) (b : β) :
    (Ok (Core.step s).bus → Ok s.bus) ∧
    (R s.bus b → Ok (Core.step s).bus → ∃ b', R (Core.step s).bus b' ∧ Core.step (s.on b) = (Core.step s).on b') :=
  q_step S _ _ _ _ _ _ _ _ _ _ _ _ _ _

end Sim
end GB
