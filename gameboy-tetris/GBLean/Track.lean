/-
  The tracked machine: the same CPU on the same hardware, which also notes when
  the program looks at something we want to vary.

  * It always notes a use of the divider.
  * With `free` set it also keeps, for every byte of VRAM, work RAM, high RAM and
    OAM, whether the byte has been written yet, and notes a use of an unwritten one.

  `trackSim`: as long as nothing was noted, a real machine whose divider is ahead
  by δ, and whose unwritten bytes are different, does the same thing.
-/
import GBLean.SimCPU
import GBLean.ShiftMem
import GBLean.Replay
namespace GB
open Sys

structure Tr where
  s    : Sys
  /-- 1 = may still differ -/
  un   : Mem
  free : Bool
  bad  : Bool

namespace Tr

/-- the timer is off, and with `free` DMA and sprites are off too -/
def good (a : Tr) : Bool := a.s.noTimer && (!a.free || a.s.noVideo)

/-- would a read of this address show something that varies? -/
def shows (a : Tr) (adr : UInt16) : Bool := adr == 0xFF04 || (a.free && a.un.at adr != 0)

@[inline] def op (a : Tr) (s : Sys) (x : Bool) : Tr := { a with s := s, bad := a.bad || !a.good || x }

instance : Bus Tr where
  tick a := a.op a.s.tick false
  peek a adr := a.s.peek adr
  readFx a adr := a.op (a.s.readFx adr) (a.shows adr)
  poke a adr v :=
    -- first what looks at the old state, so that `poke` can write in place
    let un := if a.free then a.un.wr a.s adr 0 else a.un
    let bad := a.bad || !a.good || adr == 0xFF04
    let free := a.free
    { s := a.s.poke adr v, un := un, free := free, bad := bad }
  idu a w := a.op (a.s.idu w) false
  ie a := a.s.ier
  iflag a := a.s.iflag
  hflag a := a.s.hflag
  ack a m := a.op (a.s.ack m) false
  illegal a o := a.op (a.s.raise fIllegal o.toUInt16) false

def Ok (a : Tr) : Prop := a.bad = false ∧ a.good = true

/-- `b` is the real machine that `a` stands for -/
def Rel (δ : UInt16) (a : Tr) (b : Sys) : Prop :=
  ∃ m, b = (a.s.addDiv δ).putMem m ∧ (if a.free then Agree a.un a.s.mem m else m = a.s.mem)

theorem op_ok {a : Tr} {s : Sys} {x : Bool} (h : Ok (a.op s x)) : Ok a ∧ x = false := by
  have h := h.1
  simp only [op, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
  exact ⟨⟨h.1.1, h.1.2⟩, h.2⟩

theorem ok_timer {a : Tr} (h : Ok a) : a.s.noTimer = true := by
  have := h.2; simp only [good, Bool.and_eq_true] at this; exact this.1
theorem ok_video {a : Tr} (h : Ok a) (hf : a.free = true) : a.s.noVideo = true := by
  have := h.2; simp only [good, hf, Bool.and_eq_true, Bool.not_true, Bool.false_or] at this; exact this.2

/-- an operation that ignores divider and memories preserves the relation -/
theorem rel_op {δ : UInt16} {a : Tr} {b : Sys} {x : Bool} (f : Sys → Sys)
    (hd : f (a.s.addDiv δ) = (f a.s).addDiv δ)
    (hm : a.free = true → ∀ m, f ((a.s.addDiv δ).putMem m) = (f (a.s.addDiv δ)).putMem m)
    (hk : a.free = true → (f a.s).mem = a.s.mem)
    (r : Rel δ a b) : Rel δ (a.op (f a.s) x) (f b) := by
  obtain ⟨m, rfl, hr⟩ := r
  cases hf : a.free with
  | true =>
    simp only [hf, ite_true] at hr
    refine ⟨m, ?_, ?_⟩
    · rw [hm hf, hd]; rfl
    · simp only [op, hf, ite_true, hk hf]; exact hr
  | false =>
    simp only [hf, Bool.false_eq_true, ite_false] at hr
    subst hr
    refine ⟨(f a.s).mem, ?_, ?_⟩
    · exact hd
    · simp only [op, hf, Bool.false_eq_true, ite_false]

theorem keep {f : Sys → Sys} {s : Sys} (h : ∀ m, f (s.putMem m) = (f s).putMem m) : (f s).mem = s.mem :=
  (congrArg Sys.mem (h s.mem)).trans rfl

theorem poke_mem (m : Mem) (s : Sys) (a : UInt16) (v : UInt8) (hd : s.dmaPos = 255) :
    (s.putMem m).poke a v = (s.poke a v).putMem (m.wr s a v) := by
  have h0 : ∀ m' : Mem, ((s.putMem m').dmaOn && decide (a < 0xFF00) && (decide (a ≥ 0xFE00) || (s.putMem m').dmaClash a)) = false := by
    intro m'; simp [dmaOn, putMem, hd]
  have h0' := h0 s.mem
  rw [putMem_mem] at h0'
  unfold poke Mem.wr
  simp only [h0, h0', Bool.false_eq_true, ite_false]
  by_cases c1 : a ≥ 0xFF80
  · simp only [c1, ite_true]
    by_cases c2 : (a == 0xFFFF) = true
    · simp only [c2, ite_true]; rfl
    · simp only [c2]; rw [define_mem]; rfl
  simp only [c1, ite_false]
  by_cases c2 : a ≥ 0xFF00
  · simp only [c2, ite_true]
    -- a register write
    unfold ioWrite
    refine comm_ite (fun _ => setJoy_mem ..) fun _ => comm_ite (fun _ => rfl) fun _ => ?_
    refine comm_ite (fun _ => comm_ite (fun _ => ?_) fun _ => rfl) fun _ => ?_
    · exact raise_mem m { s with sc := v &&& 0x81, serN := 8 } _ _
    refine comm_ite (fun _ => ?_) fun _ => ?_
    · unfold divReset
      have e : ∀ c : Bool, (if c = true then ({ s.putMem m with div := 0 } : Sys).timInc else { s.putMem m with div := 0 })
          = (if c = true then ({ s with div := 0 } : Sys).timInc else { s with div := 0 }).putMem m := by
        intro c; cases c
        · rfl
        · unfold timInc; comm
      dsimp only
      rw [show timBit (s.putMem m).tac (s.putMem m).div = timBit s.tac s.div from rfl, e]
      generalize (if timBit s.tac s.div = true then ({ s with div := 0 } : Sys).timInc else { s with div := 0 }) = t
      refine comm_ite (fun _ => ?_) fun _ => rfl
      unfold serialTick
      dsimp only
      comm
    refine comm_ite (fun _ => by comm) fun _ => comm_ite (fun _ => by comm) fun _ => ?_
    refine comm_ite (fun _ => comm_ite (fun _ => by unfold timInc; comm) fun _ => rfl) fun _ => comm_ite (fun _ => rfl) fun _ => ?_
    refine comm_ite (fun _ => ?_) fun _ => comm_ite (fun _ => ?_) fun _ => ?_
    · refine comm_ite (fun _ => comm_ite (fun _ => ?_) fun _ => rfl) fun _ => comm_ite (fun _ => ?_) fun _ => ?_
      · have e : (if (s.putMem m).line < 144 then (s.putMem m).raise fLcdOff 0xFF40 else s.putMem m)
            = (if s.line < 144 then s.raise fLcdOff 0xFF40 else s).putMem m := comm_ite (fun _ => raise_mem ..) (fun _ => rfl)
        dsimp only
        rw [e]; rfl
      · dsimp only
        have e : ∀ c : Bool, { (if c = true then { s.putMem m with m3u := true } else s.putMem m) with lcdc := v }
            = ({ (if c = true then { s with m3u := true } else s) with lcdc := v } : Sys).putMem m := by
          intro c; cases c <;> rfl
        exact e _
      · exact statUpd_mem m { s with lcdc := v, line := 0, cyc := 1, first := true, lyEq := false } _
    · rw [statUpd_mem]
      exact statUpd_mem m { s.statUpd 0x78 with stat := v &&& 0x78 } _
    refine comm_ite (fun _ => rfl) fun _ => comm_ite (fun _ => ?_) fun _ => comm_ite (fun _ => ?_) fun _ => by comm
    · have e : ∀ c : Bool, { (if c = true then { s.putMem m with m3u := true } else s.putMem m) with scx := v }
          = ({ (if c = true then { s with m3u := true } else s) with scx := v } : Sys).putMem m := by
        intro c; cases c <;> rfl
      exact e _
    · exact statUpd_mem m { s with lyc := v } _
  simp only [c2, ite_false]
  by_cases c3 : a ≥ 0xFE00
  · simp only [c3, ite_true]
    have e : (if (s.putMem m).oamScan = true then (s.putMem m).raise fOamBug a else if (s.putMem m).m3vague = true then (s.putMem m).raise fMode3 a else s.putMem m)
        = (if s.oamScan = true then s.raise fOamBug a else if s.m3vague = true then s.raise fMode3 a else s).putMem m :=
      comm_ite (fun _ => raise_mem ..) fun _ => comm_ite (fun _ => raise_mem ..) fun _ => rfl
    rw [e]
    have ew : (if s.oamScan = true then s.raise fOamBug a else if s.m3vague = true then s.raise fMode3 a else s).oamW = s.oamW := by
      have hr : ∀ c, (s.raise c a).oamW = s.oamW := by intro c; unfold raise; split <;> rfl
      split
      · exact hr _
      · split
        · exact hr _
        · rfl
    generalize (if s.oamScan = true then s.raise fOamBug a else if s.m3vague = true then s.raise fMode3 a else s) = t at ew ⊢
    rw [show (t.putMem m).oamW = t.oamW from rfl, ew]
    by_cases c4 : (decide (a < 0xFEA0) && s.oamW) = true
    · simp only [c4, ite_true]; rw [define_mem]; rfl
    · simp only [c4]; rfl
  simp only [c3, ite_false]
  by_cases c4 : a ≥ 0xC000
  · simp only [c4, ite_true]; rw [define_mem]; rfl
  simp only [c4, ite_false]
  by_cases c5 : a < 0x8000
  · simp only [c5, ite_true]
  simp only [c5, ite_false]
  by_cases c6 : a < 0xA000
  · simp only [c6, ite_true]
    have e : (if (s.putMem m).m3vague = true then (s.putMem m).raise fMode3 a else s.putMem m)
        = (if s.m3vague = true then s.raise fMode3 a else s).putMem m := comm_ite (fun _ => raise_mem ..) fun _ => rfl
    rw [e]
    have ew : (if s.m3vague = true then s.raise fMode3 a else s).vramW = s.vramW := by
      split
      · unfold raise; split <;> rfl
      · rfl
    generalize (if s.m3vague = true then s.raise fMode3 a else s) = t at ew ⊢
    rw [show (t.putMem m).vramW = t.vramW from rfl, ew]
    by_cases c7 : s.vramW = true
    · simp only [c7, ite_true]; rfl
    · simp only [c7]; rfl
  · simp only [c6, ite_false]

theorem peek_mem {un : Mem} (m : Mem) (s : Sys) (a : UInt16) (hd : s.dmaPos = 255) (h : Agree un s.mem m)
    (hu : un.at a = 0) : (s.putMem m).peek a = s.peek a := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h0 : ((s.putMem m).dmaOn && decide (a < 0xFF00) && (decide (a ≥ 0xFE00) || (s.putMem m).dmaClash a)) = false := by
    simp [dmaOn, putMem, hd]
  have h0' : (s.dmaOn && decide (a < 0xFF00) && (decide (a ≥ 0xFE00) || s.dmaClash a)) = false := by
    simp [dmaOn, hd]
  unfold Mem.at at hu
  unfold peek
  simp only [h0, h0', Bool.false_eq_true, ite_false]
  refine same_ite (fun _ => rfl) fun c1 => same_ite (fun c2 => same_ite (fun _ => rfl) fun c3 => ?_) fun c2 => ?_
  · simp only [c2, c3, ite_true, Bool.false_eq_true, ite_false] at hu; exact (h3.2 _ hu).symm
  simp only [c2, ite_false] at hu
  refine same_ite (fun _ => rfl) fun c3 => ?_
  simp only [c3, ite_false] at hu
  refine same_ite (fun c4 => same_ite (fun c5 => same_ite (fun _ => ?_) fun _ => rfl) fun _ => rfl) fun c4 => ?_
  · simp only [c4, c5, ite_true] at hu; exact (h4.2 _ hu).symm
  simp only [c4, ite_false] at hu
  refine same_ite (fun c5 => ?_) fun c5 => same_ite (fun c6 => same_ite (fun _ => ?_) fun _ => rfl) fun _ => rfl
  · simp only [c5, ite_true] at hu; exact (h2.2 _ hu).symm
  · simp only [c1, c5, c6, ite_true, ite_false] at hu; exact (h1.2 _ hu).symm

/-- a read changes nothing but the fault field, which no read shows -/
theorem readFx_fault (s : Sys) (a : UInt16) : ∃ f, s.readFx a = { s with fault := f } := by
  have hr : ∀ c b, ∃ f, s.raise c b = { s with fault := f } := by
    intro c b; unfold raise; split
    · exact ⟨_, rfl⟩
    · exact ⟨s.fault, rfl⟩
  have hn : ∀ b, ∃ f, s.needDef b = { s with fault := f } := by
    intro b; unfold needDef; split
    · exact hr ..
    · exact ⟨s.fault, rfl⟩
  unfold readFx
  split
  · exact ⟨s.fault, rfl⟩
  · unfold readSlow
    repeat' split
    all_goals first | exact hr .. | exact hn .. | exact ⟨s.fault, rfl⟩
theorem readFx_peek (s : Sys) (a a' : UInt16) : (s.readFx a).peek a' = s.peek a' := by
  obtain ⟨f, hf⟩ := readFx_fault s a
  rw [hf]; rfl

theorem trackSim (δ : UInt16) : Sim (Rel δ) Ok where
  tickS _ h := (op_ok h).1
  tick a b r h := by
    have o := (op_ok h).1
    exact rel_op (f := Sys.tick) (tick_div _ _ (ok_timer o))
      (fun hf m => tick_mem m (a.s.addDiv δ) (ok_timer o) (ok_video o hf))
      (fun hf => keep fun m => tick_mem m a.s (ok_timer o) (ok_video o hf)) r
  readS _ _ h := (op_ok h).1
  read a b adr r h := rel_op (f := fun s => s.readFx adr) (readFx_div ..) (fun _ m => readFx_mem ..)
      (fun _ => keep (f := fun s => s.readFx adr) fun m => readFx_mem ..) r
  peek a b adr r h := by
    obtain ⟨o, hx⟩ := op_ok h
    obtain ⟨m, rfl, hr⟩ := r
    simp only [shows, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hx
    show (((a.s.addDiv δ).putMem m).readFx adr).peek adr = (a.s.readFx adr).peek adr
    rw [readFx_peek, readFx_peek]
    cases hf : a.free with
    | true =>
      have hv := ok_video o hf
      simp only [noVideo, Bool.and_eq_true, beq_iff_eq] at hv
      simp only [hf, ite_true] at hr
      have hu : a.un.at adr = 0 := by simpa [hf] using hx.2
      rw [peek_mem m (a.s.addDiv δ) adr hv.1.2 hr hu]
      exact peek_div _ _ _ hx.1
    | false =>
      simp only [hf, Bool.false_eq_true, ite_false] at hr
      subst hr
      exact peek_div δ a.s _ hx.1
  pokeS a adr v h := by
    have h := h.1
    simp only [Bus.poke, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
    exact h.1
  poke a b adr v r h := by
    have h := h.1
    simp only [Bus.poke, Bool.or_eq_false_iff, Bool.not_eq_false', beq_eq_false_iff_ne, ne_eq] at h
    obtain ⟨o, hx⟩ := h
    obtain ⟨m, rfl, hr⟩ := r
    have hd := poke_div δ a.s adr v hx (noTimer_blind _ _ (ok_timer o))
    cases hf : a.free with
    | true =>
      have hv := ok_video o hf
      simp only [noVideo, Bool.and_eq_true, beq_iff_eq] at hv
      simp only [hf, ite_true] at hr
      refine ⟨m.wr a.s adr v, ?_, ?_⟩
      · show ((a.s.addDiv δ).putMem m).poke adr v = _
        rw [poke_mem m (a.s.addDiv δ) adr v hv.1.2, hd]; rfl
      · simp only [Bus.poke, hf, ite_true]
        have : (a.s.poke adr v).mem = a.s.mem.wr a.s adr v :=
          (congrArg Sys.mem (poke_mem a.s.mem a.s adr v hv.1.2)).trans rfl
        rw [this]
        exact hr.wr a.s adr v
    | false =>
      simp only [hf, Bool.false_eq_true, ite_false] at hr
      subst hr
      exact ⟨(a.s.poke adr v).mem, hd, by simp only [Bus.poke, hf, Bool.false_eq_true, ite_false]⟩
  iduS _ _ h := (op_ok h).1
  idu a b w r h := rel_op (f := fun s => s.idu w) (idu_div ..) (fun _ m => idu_mem ..)
      (fun _ => keep (f := fun s => s.idu w) fun m => idu_mem ..) r
  ackS _ _ h := (op_ok h).1
  ack a b x r h := rel_op (f := fun s => s.ack x) (ack_div ..) (fun _ m => ack_mem ..)
      (fun _ => keep (f := fun s => s.ack x) fun m => ack_mem ..) r
  illS _ _ h := (op_ok h).1
  ill a b o r h := rel_op (f := fun s => s.raise fIllegal o.toUInt16) (raise_div ..) (fun _ m => raise_mem ..)
      (fun _ => keep (f := fun s => s.raise fIllegal o.toUInt16) fun m => raise_mem ..) r
  ie a b r _ := by obtain ⟨m, rfl, _⟩ := r; rfl
  iflag a b r o := by
    obtain ⟨m, rfl, hr⟩ := r
    show ((a.s.addDiv δ).putMem m).iflag = a.s.iflag
    cases hf : a.free with
    | true => rw [iflag_mem _ _ (show (a.s.addDiv δ).noTimer = true from ok_timer o) (show (a.s.addDiv δ).noVideo = true from ok_video o hf), iflag_div _ _ (ok_timer o)]
    | false =>
      simp only [hf, Bool.false_eq_true, ite_false] at hr
      subst hr
      exact iflag_div δ a.s (ok_timer o)
  hflag a b r o := by
    obtain ⟨m, rfl, hr⟩ := r
    show ((a.s.addDiv δ).putMem m).hflag = a.s.hflag
    cases hf : a.free with
    | true => rw [hflag_mem _ _ (show (a.s.addDiv δ).noTimer = true from ok_timer o) (show (a.s.addDiv δ).noVideo = true from ok_video o hf), hflag_div _ _ (ok_timer o)]
    | false =>
      simp only [hf, Bool.false_eq_true, ite_false] at hr
      subst hr
      exact hflag_div δ a.s (ok_timer o)

end Tr
end GB
