/-
  Two changes to the hardware state that most of the hardware does not notice:

  * `addDiv δ`   the divider is ahead by δ;
  * `putMem m`   other contents of VRAM, work RAM, high RAM and OAM.

  Each lemma says: doing the operation and making the change commute, and under
  which condition.
-/
import GBLean.Machine
namespace GB
namespace Sys

def addDiv (δ : UInt16) (s : Sys) : Sys := { s with div := s.div + δ }

/-- contents of the four memories -/
structure Mem where
  vram : ByteArray
  wram : ByteArray
  hram : ByteArray
  oam  : ByteArray

def mem (s : Sys) : Mem := ⟨s.vram, s.wram, s.hram, s.oam⟩
def putMem (m : Mem) (s : Sys) : Sys := { s with vram := m.vram, wram := m.wram, hram := m.hram, oam := m.oam }

theorem putMem_mem (s : Sys) : s.putMem s.mem = s := rfl

/-- timer and serial clock are off: nothing in `tick` looks at the divider -/
def noTimer (s : Sys) : Bool := s.tac &&& 4 == 0 && s.timSt == 0 && s.serN == 0
/-- no DMA, and the LCD or the sprites off: nothing in `tick` looks at the memories -/
def noVideo (s : Sys) : Bool := s.dmaPend == 0 && s.dmaPos == 255 && (!s.lcdOn || s.lcdc &&& 2 == 0)

/-- pointwise commutation, pushed through `if` -/
theorem comm_ite {f : Sys → Sys} {c : Prop} [Decidable c] {x y x' y' : Sys}
    (h1 : c → x' = f x) (h2 : ¬c → y' = f y) : (if c then x' else y') = f (if c then x else y) := by
  by_cases h : c
  · simpa only [ite_eq_left h] using h1 h
  · simpa only [ite_eq_right h] using h2 h

macro "comm" : tactic => `(tactic|
  repeat' (first | rfl | (refine comm_ite (fun _ => ?_) (fun _ => ?_))))

/-! ### `dmaTick` and `tick` cut into stages (the equations hold by definition) -/

def dA (s : Sys) : Sys :=
  if s.dmaPend == 2 then { s with dmaPend := 1 }
  else if s.dmaPend == 1 then { s with dmaPend := 0, dmaPos := 0, dmaSrc := s.dma } else s
def dAdr (s : Sys) : UInt16 := (s.dmaSrc.toUInt16 <<< 8) ||| s.dmaPos.toUInt16
def dB (adr : UInt16) (s : Sys) : Sys :=
  if s.dmaSrc ≥ 0xA0 && s.dmaSrc < 0xC0 then s.raise fUnmapped adr else s
def dC (s : Sys) : Sys :=
  if s.lcdOn && s.lcdc &&& 2 != 0 && s.line < 144 then { s with m3u := true } else s
def dD (adr : UInt16) (s : Sys) : Sys :=
  if s.dmaSrc ≥ 0xC0 then s.needDef (0xC000 ||| (adr &&& 0x1FFF)) else s
def dE (s : Sys) : Sys := s.define (0xFE00 ||| s.dmaPos.toUInt16)
def dF (adr : UInt16) (s : Sys) : Sys :=
  { s with oam := s.oam.set! s.dmaPos.toNat (s.dmaRead adr), dmaPos := s.dmaPos + 1 }
theorem dmaTick_eq (s : Sys) : s.dmaTick =
    if s.dA.dmaPos == 255 then s.dA
    else if s.dA.dmaPos == 160 then { s.dA with dmaPos := 255 }
    else dF s.dA.dAdr (dE (dD s.dA.dAdr (dC (dB s.dA.dAdr s.dA)))) := rfl

def tA (s : Sys) : Sys := { s with clk := s.clk + 1, div := s.div + 4 }
def tB (s : Sys) : Sys := { s with cyc := s.cyc + 1 }
def tC (s : Sys) : Sys := if s.cyc == 114 || s.cyc == 21 || s.cyc == 1 then s.ppuEvent else s
def tD (s : Sys) : Sys := if s.stat != 0 || s.statLine then s.statUpd s.stat else s
def tE (s : Sys) : Sys := if s.lcdOn then tD (tC (tB s)) else s
def tF (s : Sys) : Sys := if s.dmaPend != 0 || s.dmaOn then s.dmaTick else s
theorem tick_eq (s : Sys) (h : s.noTimer = true) : s.tick = tF (tE (tA s)) := by
  simp only [noTimer, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have t0 : ((tA s).tac &&& 4 != 0 || (tA s).timSt != 0) = false := by simp [tA, h1, h2]
  have t1 : ((tA s).serN != 0) = false := by simp [tA, h3]
  show tF (tE (if ((if ((tA s).tac &&& 4 != 0 || (tA s).timSt != 0) = true then (tA s).timerTick s.div else tA s).serN != 0) = true
    then (if ((tA s).tac &&& 4 != 0 || (tA s).timSt != 0) = true then (tA s).timerTick s.div else tA s).serialTick s.div
    else (if ((tA s).tac &&& 4 != 0 || (tA s).timSt != 0) = true then (tA s).timerTick s.div else tA s))) = _
  rw [t0]; simp only [Bool.false_eq_true, ite_false]
  rw [t1]; simp only [Bool.false_eq_true, ite_false]

/-! ### The divider -/
section Div
variable (δ : UInt16) (s : Sys)

theorem raise_div (c a) : (s.addDiv δ).raise c a = (s.raise c a).addDiv δ := by
  unfold raise; comm
theorem irq_div (m) : (s.addDiv δ).irq m = (s.irq m).addDiv δ := rfl
theorem define_div (a) : (s.addDiv δ).define a = (s.define a).addDiv δ := by
  unfold define; dsimp only; comm
theorem needDef_div (a) : (s.addDiv δ).needDef a = (s.needDef a).addDiv δ := by
  unfold needDef; exact comm_ite (fun _ => raise_div ..) (fun _ => rfl)
theorem setJoy_div (p j) : (s.addDiv δ).setJoy p j = (s.setJoy p j).addDiv δ := by
  unfold setJoy; dsimp only; comm
theorem latch_div (b) : (s.addDiv δ).latch b = (s.latch b).addDiv δ := by
  unfold latch
  have h1 : (if (s.addDiv δ).clk ≥ frameLen then { s.addDiv δ with clk := (s.addDiv δ).clk - frameLen } else s.addDiv δ)
      = (if s.clk ≥ frameLen then { s with clk := s.clk - frameLen } else s).addDiv δ := by comm
  dsimp only
  rw [h1]
  generalize (if s.clk ≥ frameLen then { s with clk := s.clk - frameLen } else s) = t
  have h2 : (if (b &&& 3 == 3 || b &&& 12 == 12) = true then (t.addDiv δ).raise fJoypad b.toUInt16 else t.addDiv δ)
      = (if (b &&& 3 == 3 || b &&& 12 == 12) = true then t.raise fJoypad b.toUInt16 else t).addDiv δ :=
    comm_ite (fun _ => raise_div ..) (fun _ => rfl)
  rw [h2]
  exact setJoy_div ..
theorem statUpd_div (en) : (s.addDiv δ).statUpd en = (s.statUpd en).addDiv δ := by
  unfold statUpd
  refine comm_ite (fun _ => rfl) (fun _ => ?_)
  dsimp only
  have h1 : (if (en &&& 8 != 0 && (s.addDiv δ).m3vague) = true then (s.addDiv δ).raise fMode3 0xFF41 else s.addDiv δ)
      = (if (en &&& 8 != 0 && s.m3vague) = true then s.raise fMode3 0xFF41 else s).addDiv δ :=
    comm_ite (fun _ => raise_div ..) (fun _ => rfl)
  rw [h1]
  generalize (if (en &&& 8 != 0 && s.m3vague) = true then s.raise fMode3 0xFF41 else s) = t
  have h2 : ∀ (c : Bool) (l : Bool), { (if c = true then (t.addDiv δ).irq 2 else t.addDiv δ) with statLine := l }
      = ({ (if c = true then t.irq 2 else t) with statLine := l } : Sys).addDiv δ := by
    intro c l; cases c <;> rfl
  exact h2 _ _
/-- `startMode3` with its two conditions named -/
theorem startMode3_cases (s : Sys) : s.startMode3 =
    (let extra := (s.scx &&& 7).toNat + s.objPenalty
     let e := if s.first then extra + 2 else extra
     let c1 := s.lcdc &&& 0x20 != 0 || (s.undefN != 0 && s.lcdc &&& 2 != 0 &&
        (List.range 160).any fun i => s.undef.get! (0x2080 + i) != 0)
     let c2 := s.first && extra % 4 ≥ 2
     { s with m3u := s.m3u || c1 || c2, m3i := (64 + (e + 1) / 4).toUInt8
              m3late := e % 4 == 1 || e % 4 == 2, m3v := (64 + extra / 4).toUInt8 }) := by
  unfold startMode3
  dsimp only
  generalize (s.lcdc &&& 0x20 != 0 || (s.undefN != 0 && s.lcdc &&& 2 != 0 &&
        (List.range 160).any fun i => s.undef.get! (0x2080 + i) != 0)) = c1
  cases c1
  · simp only [Bool.false_eq_true, ite_false, Bool.or_false]
    generalize (s.first && decide (((s.scx &&& 7).toNat + s.objPenalty) % 4 ≥ 2)) = c2
    cases c2 <;> simp
  · simp only [ite_true, Bool.or_true, Bool.true_or]
    split <;> rfl
theorem startMode3_div : (s.addDiv δ).startMode3 = s.startMode3.addDiv δ := by
  rw [startMode3_cases, startMode3_cases]; rfl
theorem ppuEvent_div : (s.addDiv δ).ppuEvent = s.ppuEvent.addDiv δ := by
  unfold ppuEvent
  refine comm_ite (fun _ => rfl) (fun _ => comm_ite (fun _ => comm_ite (fun _ => startMode3_div ..) (fun _ => rfl)) (fun _ => ?_))
  comm
theorem dA_div : (s.addDiv δ).dA = s.dA.addDiv δ := by unfold dA; comm
theorem dB_div (a) : (s.addDiv δ).dB a = (s.dB a).addDiv δ := comm_ite (fun _ => raise_div ..) (fun _ => rfl)
theorem dC_div : (s.addDiv δ).dC = s.dC.addDiv δ := by unfold dC; comm
theorem dD_div (a) : (s.addDiv δ).dD a = (s.dD a).addDiv δ := comm_ite (fun _ => needDef_div ..) (fun _ => rfl)
theorem dE_div : (s.addDiv δ).dE = s.dE.addDiv δ := define_div ..
theorem dmaTick_div : (s.addDiv δ).dmaTick = s.dmaTick.addDiv δ := by
  rw [dmaTick_eq, dmaTick_eq, dA_div]
  generalize s.dA = t
  refine comm_ite (fun _ => rfl) (fun _ => comm_ite (fun _ => rfl) (fun _ => ?_))
  rw [show (t.addDiv δ).dAdr = t.dAdr from rfl, dB_div, dC_div, dD_div, dE_div]
  rfl

theorem tC_div : (s.addDiv δ).tC = s.tC.addDiv δ := comm_ite (fun _ => ppuEvent_div ..) (fun _ => rfl)
theorem tD_div : (s.addDiv δ).tD = s.tD.addDiv δ := comm_ite (fun _ => statUpd_div ..) (fun _ => rfl)
theorem tE_div : (s.addDiv δ).tE = s.tE.addDiv δ := by
  refine comm_ite (fun _ => ?_) (fun _ => rfl)
  rw [show (s.addDiv δ).tB = s.tB.addDiv δ from rfl, tC_div, tD_div]
theorem tF_div : (s.addDiv δ).tF = s.tF.addDiv δ := comm_ite (fun _ => dmaTick_div ..) (fun _ => rfl)
theorem tick_div (h : s.noTimer = true) : (s.addDiv δ).tick = s.tick.addDiv δ := by
  rw [tick_eq _ h, tick_eq _ (show (s.addDiv δ).noTimer = true from h)]
  rw [show (s.addDiv δ).tA = s.tA.addDiv δ by simp only [tA, addDiv, UInt16.add_assoc, UInt16.add_comm 4 δ]]
  rw [tE_div, tF_div]

theorem readSlow_div (a) : (s.addDiv δ).readSlow a = (s.readSlow a).addDiv δ := by
  unfold readSlow
  repeat' (first | exact raise_div .. | exact needDef_div .. | rfl | (refine comm_ite (fun _ => ?_) (fun _ => ?_)))
theorem readFx_div (a) : (s.addDiv δ).readFx a = (s.readFx a).addDiv δ :=
  comm_ite (fun _ => rfl) (fun _ => readSlow_div ..)
omit δ s in
theorem same_ite {τ : Type} {c : Prop} [Decidable c] {x y x' y' : τ}
    (h1 : c → x' = x) (h2 : ¬c → y' = y) : (if c then x' else y') = (if c then x else y) := by
  by_cases h : c
  · simpa only [ite_eq_left h] using h1 h
  · simpa only [ite_eq_right h] using h2 h
omit δ s in
theorem ff04 {a : UInt16} (h1 : a ≥ 0xFF00) (h2 : a.toUInt8 = 4) : a = 0xFF04 := by
  have h3 : a.toNat % 256 = 4 := by
    have := congrArg UInt8.toNat h2
    simpa using this
  have h4 : 0xFF00 ≤ a.toNat := UInt16.le_iff_toNat_le.mp h1
  have h5 := a.toNat_lt
  apply UInt16.toNat_inj.mp
  show a.toNat = 65284
  omega
theorem ioRead_div (r) (h : r ≠ 4) : (s.addDiv δ).ioRead r = s.ioRead r := by
  unfold ioRead
  repeat' (first | rfl | (refine same_ite (fun _ => ?_) (fun _ => ?_)))
  rename_i h'
  exact absurd (by simpa using h') h
theorem peek_div (a) (h : a ≠ 0xFF04) : (s.addDiv δ).peek a = s.peek a := by
  unfold peek
  refine same_ite (fun _ => rfl) fun _ => same_ite (fun _ => rfl) fun _ => same_ite (fun _ => rfl) fun _ => ?_
  exact same_ite (fun h1 => ioRead_div _ _ _ fun h2 => h (ff04 h1 h2)) (fun _ => rfl)
theorem ack_div (m) : (s.addDiv δ).ack m = (s.ack m).addDiv δ := by
  unfold ack
  have h : (if (m != 0 && (s.addDiv δ).ifl &&& m == 0) = true then (s.addDiv δ).raise fIntRace 0xFF0F else s.addDiv δ)
      = (if (m != 0 && s.ifl &&& m == 0) = true then s.raise fIntRace 0xFF0F else s).addDiv δ :=
    comm_ite (fun _ => raise_div ..) (fun _ => rfl)
  dsimp only
  rw [h]; rfl
theorem idu_div (a) : (s.addDiv δ).idu a = (s.idu a).addDiv δ := comm_ite (fun _ => raise_div ..) (fun _ => rfl)
theorem iflag_div (h : s.noTimer = true) : (s.addDiv δ).iflag = s.iflag := by
  rw [iflag_eq, iflag_eq, tick_div δ s h]; rfl
theorem hflag_div (h : s.noTimer = true) : (s.addDiv δ).hflag = s.hflag := by
  unfold hflag
  rw [tick_div δ s h]; rfl
omit δ s in
theorem timBit_off {t : UInt8} (h : t &&& 4 = 0) (d : UInt16) : timBit t d = false := by
  simp [timBit, h]
/-- the timer is off, or does not see the difference -/
def TimerBlind : Prop := s.tac &&& 4 = 0 ∨ ∀ t, timBit t (s.div + δ) = timBit t s.div
theorem noTimer_blind (h : s.noTimer = true) : TimerBlind δ s := by
  simp only [noTimer, Bool.and_eq_true, beq_iff_eq] at h; exact Or.inl h.1.1
theorem ioWrite_div (r v) (h : r ≠ 4) (h2 : TimerBlind δ s) : (s.addDiv δ).ioWrite r v = (s.ioWrite r v).addDiv δ := by
  unfold ioWrite
  refine comm_ite (fun _ => setJoy_div ..) fun _ => comm_ite (fun _ => rfl) fun _ => ?_
  refine comm_ite (fun _ => comm_ite (fun _ => ?_) fun _ => rfl) fun _ => ?_
  · exact raise_div δ { s with sc := v &&& 0x81, serN := 8 } _ _
  refine comm_ite (fun h' => absurd (by simpa using h') h) fun _ => ?_
  refine comm_ite (fun _ => by comm) fun _ => comm_ite (fun _ => by comm) fun _ => ?_
  refine comm_ite (fun _ => ?_) fun _ => comm_ite (fun _ => rfl) fun _ => ?_
  · rcases h2 with ht | ht
    · simp only [show (s.addDiv δ).tac = s.tac from rfl, timBit_off ht, Bool.false_and, Bool.false_eq_true, ite_false]
      rfl
    · simp only [show (s.addDiv δ).tac = s.tac from rfl, show (s.addDiv δ).div = s.div + δ from rfl, ht]
      refine comm_ite (fun _ => ?_) fun _ => rfl
      unfold timInc; comm
  refine comm_ite (fun _ => ?_) fun _ => comm_ite (fun _ => ?_) fun _ => ?_
  · -- LCDC
    refine comm_ite (fun _ => comm_ite (fun _ => ?_) fun _ => rfl) fun _ => comm_ite (fun _ => ?_) fun _ => ?_
    · have e : (if (s.addDiv δ).line < 144 then (s.addDiv δ).raise fLcdOff 0xFF40 else s.addDiv δ)
          = (if s.line < 144 then s.raise fLcdOff 0xFF40 else s).addDiv δ := comm_ite (fun _ => raise_div ..) (fun _ => rfl)
      dsimp only
      rw [e]; rfl
    · dsimp only
      have e : ∀ c : Bool, { (if c = true then { s.addDiv δ with m3u := true } else s.addDiv δ) with lcdc := v }
          = ({ (if c = true then { s with m3u := true } else s) with lcdc := v } : Sys).addDiv δ := by
        intro c; cases c <;> rfl
      exact e _
    · exact statUpd_div δ { s with lcdc := v, line := 0, cyc := 1, first := true, lyEq := false } _
  · -- STAT
    rw [statUpd_div]
    exact statUpd_div δ { s.statUpd 0x78 with stat := v &&& 0x78 } _
  refine comm_ite (fun _ => rfl) fun _ => comm_ite (fun _ => ?_) fun _ => comm_ite (fun _ => ?_) fun _ => by comm
  · have e : ∀ c : Bool, { (if c = true then { s.addDiv δ with m3u := true } else s.addDiv δ) with scx := v }
        = ({ (if c = true then { s with m3u := true } else s) with scx := v } : Sys).addDiv δ := by
      intro c; cases c <;> rfl
    exact e _
  · exact statUpd_div δ { s with lyc := v } _

/-! `poke` cut into the cases that touch memory. -/

theorem poke_div (a v) (h : a ≠ 0xFF04) (h2 : TimerBlind δ s) : (s.addDiv δ).poke a v = (s.poke a v).addDiv δ := by
  unfold poke
  refine comm_ite (fun _ => comm_ite (fun _ => rfl) fun _ => raise_div ..) fun _ => ?_
  refine comm_ite (fun _ => comm_ite (fun _ => rfl) fun _ => ?_) fun _ => ?_
  · rw [define_div]; rfl
  refine comm_ite (fun h1 => ioWrite_div _ _ _ _ (fun h3 => h (ff04 h1 h3)) h2) fun _ => ?_
  refine comm_ite (fun _ => ?_) fun _ => comm_ite (fun _ => ?_) fun _ => comm_ite (fun _ => rfl) fun _ => comm_ite (fun _ => ?_) fun _ => rfl
  · have e : (if (s.addDiv δ).oamScan = true then (s.addDiv δ).raise fOamBug a else if (s.addDiv δ).m3vague = true then (s.addDiv δ).raise fMode3 a else s.addDiv δ)
        = (if s.oamScan = true then s.raise fOamBug a else if s.m3vague = true then s.raise fMode3 a else s).addDiv δ :=
      comm_ite (fun _ => raise_div ..) fun _ => comm_ite (fun _ => raise_div ..) fun _ => rfl
    dsimp only
    rw [e]
    refine comm_ite (fun _ => ?_) fun _ => rfl
    rw [define_div]; rfl
  · rw [define_div]; rfl
  · have e : (if (s.addDiv δ).m3vague = true then (s.addDiv δ).raise fMode3 a else s.addDiv δ)
        = (if s.m3vague = true then s.raise fMode3 a else s).addDiv δ := comm_ite (fun _ => raise_div ..) fun _ => rfl
    dsimp only
    rw [e]
    exact comm_ite (fun _ => rfl) fun _ => rfl
end Div
end Sys
end GB
