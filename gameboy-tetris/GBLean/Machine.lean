/-
  Everything in the DMG Game Boy that is not the CPU: memory map, divider,
  timer, joypad, serial port, OAM DMA, interrupt flags and PPU timing.

  Resolution is one M-cycle (4 clocks).  Pixels and sound are not produced.
  Anything the model does not know how to answer sets `fault`; the checker
  rejects any run in which `fault` is ever non-zero.
-/
import GBLean.CPU
namespace GB

/-- M-cycles per input frame (70224 clocks). -/
def frameLen : UInt32 := 17556

/-! Fault codes (stored in bits 16-31 of `fault`, the address in bits 0-15). -/
def fIllegal   : UInt32 := 1   -- undefined opcode or STOP
def fUnmapped  : UInt32 := 2   -- read of A000-BFFF or FEA0-FEFF
def fAudio     : UInt32 := 3   -- read of an audio register or wave RAM
def fDmaBus    : UInt32 := 4   -- CPU used the bus that OAM DMA is using
def fOamBug    : UInt32 := 5   -- access that triggers the DMG OAM corruption bug
def fMode3     : UInt32 := 6   -- the result depends on a mode 3 length the model does not know
def fJoypad    : UInt32 := 8   -- opposite directions pressed together
def fLcdOff    : UInt32 := 9   -- LCD switched off outside vblank
def fSerial    : UInt32 := 10  -- serial transfer on the internal clock
def fIntRace   : UInt32 := 11  -- interrupt acknowledged in the very M-cycle that raises it
def fUninit    : UInt32 := 12  -- read of a RAM byte that nothing has written since power-on

structure Sys where
  /-- cartridge ROM; no step ever changes it -/
  rom  : ByteArray
  vram : ByteArray
  wram : ByteArray
  oam  : ByteArray
  hram : ByteArray
  /-- 1 for every RAM byte not written since power-on, whose contents are
  therefore unknown: work RAM at 0, high RAM at 0x2000, OAM at 0x2080 -/
  undef : ByteArray
  /-- number of ones in `undef` -/
  undefN : UInt32
  /-- first fault, 0 if none: code <<< 16 | address -/
  fault : UInt32
  /-- M-cycles since the current input frame began -/
  clk  : UInt32
  /-- the internal 16-bit divider, +4 per M-cycle; DIV is its high byte.
  This is the value that a CPU access in the current M-cycle sees.  The real
  counter is incremented just after that access, so it is 4 ahead of this
  field; see `Sys.iflag`. -/
  div  : UInt16
  /-- held buttons, 1 = pressed: Right Left Up Down A B Select Start from bit 0 -/
  joy  : UInt8
  /-- P1 select bits (bits 4 and 5 as written) -/
  p1   : UInt8
  sb   : UInt8
  /-- SC, bits 7 and 0 only -/
  sc   : UInt8
  /-- bits left to shift in an internal-clock transfer -/
  serN : UInt8
  tima : UInt8
  tma  : UInt8
  /-- TAC, bits 0-2 only -/
  tac  : UInt8
  /-- 1 = TIMA overflowed in this M-cycle, 2 = TIMA is being reloaded in this M-cycle -/
  timSt : UInt8
  /-- interrupt flags, 5 bits -/
  ifl  : UInt8
  ier  : UInt8
  lcdc : UInt8
  /-- STAT interrupt enables, bits 3-6 only -/
  stat : UInt8
  scy  : UInt8
  scx  : UInt8
  lyc  : UInt8
  bgp  : UInt8
  obp0 : UInt8
  obp1 : UInt8
  wy   : UInt8
  wx   : UInt8
  /-- PPU line 0-153 and M-cycle 0-113 within it (0, 0 while the LCD is off) -/
  line : UInt8
  cyc  : UInt8
  /-- M-cycle of this line in which a read first sees the mode 0 interrupt -/
  m3i  : UInt8
  /-- the mode 0 interrupt rises late within the M-cycle, see `Sys.lateIrq` -/
  m3late : Bool
  /-- M-cycle of this line at which STAT shows mode 0 and VRAM/OAM open -/
  m3v  : UInt8
  /-- the end of mode 3 on this line is not known exactly (window, OAM DMA or a
  register change interfered): anything that would reveal it is a fault -/
  m3u  : Bool
  /-- this is line 0 just after the LCD was switched on: it has no mode 2 -/
  first : Bool
  /-- current level of the internal STAT interrupt line -/
  statLine : Bool
  /-- LY=LYC flag, only meaningful while the LCD is off (it freezes) -/
  lyEq : Bool
  /-- last value written to FF46 -/
  dma  : UInt8
  /-- 2, 1: M-cycles until a requested DMA starts; 0: none requested -/
  dmaPend : UInt8
  /-- source page of the running DMA -/
  dmaSrc : UInt8
  /-- bytes copied so far; 255 = no DMA running -/
  dmaPos : UInt8
deriving DecidableEq

namespace Sys

/-- record a fault; the first one is kept -/
@[inline] def raise (s : Sys) (code : UInt32) (adr : UInt16) : Sys :=
  if s.fault == 0 then { s with fault := (code <<< 16) ||| adr.toUInt32 } else s

@[inline] def irq (s : Sys) (mask : UInt8) : Sys := { s with ifl := s.ifl ||| mask }

@[inline] def byteAt (m : ByteArray) (i : UInt16) : UInt8 := m.get! i.toNat

/-- index in `undef` of an address in work RAM, its echo, high RAM or OAM -/
@[inline] def undefIx (adr : UInt16) : UInt16 :=
  if adr ≥ 0xFF80 then 0x2000 + (adr &&& 0x7F)
  else if adr ≥ 0xFE00 then 0x2080 + (adr &&& 0xFF)
  else adr &&& 0x1FFF

/-- note that a RAM byte has been written -/
@[inline] def define (s : Sys) (adr : UInt16) : Sys :=
  if s.undefN == 0 then s
  else
    let i := (undefIx adr).toNat
    if s.undef.get! i == 0 then s
    else { s with undef := s.undef.set! i 0, undefN := s.undefN - 1 }

/-- fault if a RAM byte about to be read was never written -/
@[inline] def needDef (s : Sys) (adr : UInt16) : Sys :=
  if s.undefN != 0 && s.undef.get! (undefIx adr).toNat != 0 then s.raise fUninit adr else s

/-! ### Joypad -/

/-- low nibble of P1: a line is 0 if a pressed button is on a selected row -/
@[inline] def p1Lines (sel joy : UInt8) : UInt8 :=
  let dirs := if sel &&& 0x10 == 0 then joy &&& 0xF else 0
  let btns := if sel &&& 0x20 == 0 then joy >>> 4 else 0
  0xF ^^^ (dirs ||| btns)

/-- change the held buttons and/or the row selection; any line falling from 1
to 0 requests the joypad interrupt -/
def setJoy (s : Sys) (sel joy : UInt8) : Sys :=
  let old := p1Lines s.p1 s.joy
  let new := p1Lines sel joy
  let s := { s with p1 := sel, joy := joy }
  if old &&& (new ^^^ 0xF) != 0 then s.irq 0x10 else s

/-- take the next joypad byte -/
def latch (s : Sys) (b : UInt8) : Sys :=
  let s := if s.clk ≥ frameLen then { s with clk := s.clk - frameLen } else s
  let s := if b &&& 3 == 3 || b &&& 12 == 12 then s.raise fJoypad b.toUInt16 else s
  s.setJoy s.p1 b

/-! ### Divider and timer -/

/-- the divider bit whose falling edge clocks TIMA; 0 if the timer is off -/
@[inline] def timBit (tac : UInt8) (div : UInt16) : Bool :=
  tac &&& 4 != 0 &&
  (div &&& (if tac &&& 3 == 0 then 0x200 else if tac &&& 3 == 1 then 0x8
    else if tac &&& 3 == 2 then 0x20 else 0x80)) != 0

@[inline] def timInc (s : Sys) : Sys :=
  if s.tima == 0xFF then { s with tima := 0, timSt := 1 } else { s with tima := s.tima + 1 }

/-- timer part of an M-cycle in which the divider went from `old` to `s.div` -/
def timerTick (s : Sys) (old : UInt16) : Sys :=
  let s :=
    if s.timSt == 1 then { s with tima := s.tma, timSt := 2, ifl := s.ifl ||| 4 }
    else if s.timSt == 2 then { s with timSt := 0 } else s
  if timBit s.tac old && !timBit s.tac s.div then s.timInc else s

/-- serial part: with no cable, an internal-clock transfer shifts in ones -/
def serialTick (s : Sys) (old : UInt16) : Sys :=
  if old &&& 0x100 != 0 && s.div &&& 0x100 == 0 then
    let s := { s with sb := (s.sb <<< 1) ||| 1, serN := s.serN - 1 }
    if s.serN == 0 then { s with sc := s.sc &&& 0x7F, ifl := s.ifl ||| 8 } else s
  else s

/-- the divider jumps to 0; edges are seen by the timer and the serial clock -/
def divReset (s : Sys) : Sys :=
  let old := s.div
  let s := { s with div := 0 }
  let s := if timBit s.tac old then s.timInc else s
  if s.serN != 0 then s.serialTick old else s

/-! ### PPU timing -/

@[inline] def lcdOn (s : Sys) : Bool := s.lcdc &&& 0x80 != 0

/-- LY as the CPU reads it -/
@[inline] def ly (s : Sys) : UInt8 :=
  if s.line == 153 && s.cyc != 0 then 0 else s.line

/-- STAT mode bits as the CPU reads them -/
def mode (s : Sys) : UInt8 :=
  if !s.lcdOn then 0
  else if s.line ≥ 144 then (if s.line == 144 && s.cyc == 0 then 0 else 1)
  else if s.cyc < 21 then (if s.first || s.cyc == 0 then 0 else 2)
  else if s.cyc < s.m3v then 3 else 0

/-- the LY=LYC comparator.  It is blind in the first M-cycle of a line (except
line 0) and line 153 turns into 0 early. -/
def coinc (s : Sys) : Bool :=
  if !s.lcdOn then s.lyEq
  else if s.line == 153 then
    (s.cyc == 1 && s.lyc == 153) || (s.cyc ≥ 3 && s.lyc == 0)
  else if s.cyc == 0 && s.line != 0 then false
  else s.line == s.lyc

/-- level of the STAT interrupt line for given enable bits -/
def statLevel (s : Sys) (en : UInt8) : Bool :=
  (en &&& 0x40 != 0 && s.coinc) ||
  (en &&& 0x08 != 0 && s.line < 144 && s.cyc ≥ 21 && s.cyc ≥ s.m3i) ||
  (en &&& 0x10 != 0 && s.line ≥ 144 && !(s.line == 144 && s.cyc == 0)) ||
  (en &&& 0x20 != 0 && !s.first &&
    (if s.line == 0 then s.cyc == 1 else s.line ≤ 144 && s.cyc == 0))

/-- would VRAM/OAM access or STAT now reveal a mode 3 length the model does not
know?  Mode 3 lasts between 172 and 289 clocks (Pan Docs), so it ends between
M-cycles 64 and 94 of the line. -/
@[inline] def m3vague (s : Sys) : Bool :=
  s.m3u && s.lcdOn && s.line < 144 && s.cyc ≥ 64 && s.cyc < 95

/-- recompute the STAT line; a rising edge requests the interrupt.  The line
keeps its level while the LCD is off. -/
def statUpd (s : Sys) (en : UInt8) : Sys :=
  if !s.lcdOn then s
  else
    let s := if en &&& 8 != 0 && s.m3vague then s.raise fMode3 0xFF41 else s
    let new := s.statLevel en
    let s := if new && !s.statLine then s.irq 2 else s
    { s with statLine := new }

/-- Mode 3 delay from the sprites on this line, in clocks (Pan Docs, "OBJ
penalty algorithm").  Sprites are taken in order of X; each costs 6, plus, for
the first sprite over each background tile, the wait for that tile's fetch. -/
def objPenalty (s : Sys) : Nat := Id.run do
  if s.lcdc &&& 2 == 0 then return 0
  let h : Nat := if s.lcdc &&& 4 != 0 then 16 else 8
  -- the first ten sprites in OAM order that cover the line
  let mut xs : List Nat := []
  let mut n := 0
  for i in [0:40] do
    let y := (s.oam.get! (4 * i)).toNat
    if n < 10 && y ≤ s.line.toNat + 16 && s.line.toNat + 16 < y + h then
      n := n + 1
      let x := (s.oam.get! (4 * i + 1)).toNat
      if x < 168 then xs := x :: xs
  -- cost of the leftmost sprite of each tile, plus 6 per sprite
  let sc := s.scx.toNat
  let mut total := 6 * xs.length
  let mut seen : List (Nat × Nat) := []   -- (tile, smallest x)
  for x in xs do
    let tile := (x + sc) / 8
    match seen.find? (·.1 == tile) with
    | some (_, x') => if x < x' then seen := (tile, x) :: seen.filter (·.1 != tile)
    | none => seen := (tile, x) :: seen
  for (_, x) in seen do
    if x == 0 then total := total + 5
    else total := total + (7 - (x + sc) % 8 - 2)
  return total

/-- start of mode 3: fix its length -/
def startMode3 (s : Sys) : Sys :=
  let extra := (s.scx &&& 7).toNat + s.objPenalty
  -- the interrupt comes 2 clocks later on line 0 just after the LCD was switched on
  let e := if s.first then extra + 2 else extra
  let s := if s.lcdc &&& 0x20 != 0 ||
      (s.undefN != 0 && s.lcdc &&& 2 != 0 && (List.range 160).any fun i => s.undef.get! (0x2080 + i) != 0)
    then { s with m3u := true } else s
  -- whether STAT, VRAM and OAM follow by the same 2 clocks is not tested by anything we know:
  -- where that would change the M-cycle, treat the length as unknown
  let s := if s.first && extra % 4 ≥ 2 then { s with m3u := true } else s
  { s with m3i := (64 + (e + 1) / 4).toUInt8, m3late := e % 4 == 1 || e % 4 == 2
           m3v := (64 + extra / 4).toUInt8 }

/-- things that happen at particular M-cycles of a line; `cyc` was just advanced -/
def ppuEvent (s : Sys) : Sys :=
  if s.cyc == 114 then
    { s with cyc := 0, line := if s.line == 153 then 0 else s.line + 1, first := false
             m3u := false }
  else if s.cyc == 21 then
    if s.line < 144 then s.startMode3 else s
  else if s.line == 144 then s.irq 1   -- cyc = 1
  else s

def ack (s : Sys) (mask : UInt8) : Sys :=
  let s := if mask != 0 && s.ifl &&& mask == 0 then s.raise fIntRace 0xFF0F else s
  { s with ifl := s.ifl &&& (mask ^^^ 0xFF) }

/-! ### OAM DMA -/

/-- what the DMA unit reads; E000-FFFF is the echo of work RAM -/
def dmaRead (s : Sys) (adr : UInt16) : UInt8 :=
  if adr < 0x8000 then byteAt s.rom adr
  else if adr < 0xA000 then byteAt s.vram (adr &&& 0x1FFF)
  else if adr < 0xC000 then 0xFF
  else byteAt s.wram (adr &&& 0x1FFF)

@[inline] def dmaOn (s : Sys) : Bool := s.dmaPos != 255

def dmaTick (s : Sys) : Sys :=
  let s :=
    if s.dmaPend == 2 then { s with dmaPend := 1 }
    else if s.dmaPend == 1 then { s with dmaPend := 0, dmaPos := 0, dmaSrc := s.dma } else s
  if s.dmaPos == 255 then s
  else if s.dmaPos == 160 then { s with dmaPos := 255 }
  else
    let adr := (s.dmaSrc.toUInt16 <<< 8) ||| s.dmaPos.toUInt16
    let s := if s.dmaSrc ≥ 0xA0 && s.dmaSrc < 0xC0 then s.raise fUnmapped adr else s
    -- what the PPU sees in OAM now is not modelled; it only matters if sprites are on
    let s := if s.lcdOn && s.lcdc &&& 2 != 0 && s.line < 144 then { s with m3u := true } else s
    let s := if s.dmaSrc ≥ 0xC0 then s.needDef (0xC000 ||| (adr &&& 0x1FFF)) else s
    let s := s.define (0xFE00 ||| s.dmaPos.toUInt16)
    let v := s.dmaRead adr
    { s with oam := s.oam.set! s.dmaPos.toNat v, dmaPos := s.dmaPos + 1 }

/-! ### One M-cycle -/

def tick (s : Sys) : Sys :=
  let old := s.div
  let s := { s with clk := s.clk + 1, div := s.div + 4 }
  let s := if s.tac &&& 4 != 0 || s.timSt != 0 then s.timerTick old else s
  let s := if s.serN != 0 then s.serialTick old else s
  let s :=
    if s.lcdOn then
      let s := { s with cyc := s.cyc + 1 }
      let s := if s.cyc == 114 || s.cyc == 21 || s.cyc == 1 then s.ppuEvent else s
      if s.stat != 0 || s.statLine then s.statUpd s.stat else s
    else s
  if s.dmaPend != 0 || s.dmaOn then s.dmaTick else s

/-! ### Interrupt sampling -/

/-- Certain to raise no interrupt flag in the next M-cycle.  (Only there to make
`iflag` fast: `iflag_eq` proves that it changes nothing.) -/
@[inline] def quiet (s : Sys) : Bool :=
  s.timSt != 1 && s.serN == 0 &&
  (!s.lcdOn || (s.stat == 0 && !(s.line == 144 && s.cyc == 0)))

/-- The IF bits on which the CPU decides, at the end of this M-cycle, whether to
take an interrupt.  They are the bits a CPU read of IF would return in the
**next** M-cycle.

Within an M-cycle a CPU read latches IF early; flags may still rise after that,
and the decision to take an interrupt, at the end of the M-cycle, sees them.  So
an instruction can read a 0 from IF and yet be followed by the dispatch.
gbmicrotest shows this directly, for example `hblank_int_scx0_if_b` and
`line_144_oam_int_b`; mooneye's `timer/rapid_toggle` and `boot_sclk_align` need
it for the timer and the serial port. -/
@[inline] def iflag (s : Sys) : UInt8 :=
  if s.quiet then s.ifl else s.tick.ifl

theorem raise_ifl (s : Sys) (c : UInt32) (a : UInt16) : (s.raise c a).ifl = s.ifl := by
  unfold raise; split <;> rfl
theorem define_ifl (s : Sys) (a : UInt16) : (s.define a).ifl = s.ifl := by
  unfold define; split
  · rfl
  · dsimp only; split <;> rfl
theorem needDef_ifl (s : Sys) (a : UInt16) : (s.needDef a).ifl = s.ifl := by
  unfold needDef; split
  · exact raise_ifl ..
  · rfl
theorem dmaTick_ifl (s : Sys) : s.dmaTick.ifl = s.ifl := by
  unfold dmaTick
  repeat' (first | split | rfl | simp only [define_ifl, needDef_ifl, raise_ifl])

/-- what `quiet` looks at, and IF -/
def SameQ (a b : Sys) : Prop :=
  a.ifl = b.ifl ∧ a.serN = b.serN ∧ a.lcdc = b.lcdc ∧ a.stat = b.stat ∧ a.line = b.line ∧ a.cyc = b.cyc

theorem timInc_same (s : Sys) : SameQ s.timInc s := by
  unfold timInc; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem timerTick_same (s : Sys) (old : UInt16) (h : s.timSt ≠ 1) : SameQ (s.timerTick old) s := by
  have h1 : (s.timSt == 1) = false := by simpa using h
  unfold timerTick
  simp only [h1, Bool.false_eq_true, ite_false]
  split <;> split <;>
    first | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | (exact timInc_same _)

theorem startMode3_ifl (s : Sys) : s.startMode3.ifl = s.ifl := by
  unfold startMode3; dsimp only; split <;> split <;> rfl

theorem statUpd_zero_ifl (s : Sys) : (s.statUpd 0).ifl = s.ifl := by
  unfold statUpd
  split
  · rfl
  · simp [statLevel]

theorem ppuEvent_same (s : Sys) (h : ¬(s.line = 144 ∧ s.cyc = 1)) (hc : s.cyc = 114 ∨ s.cyc = 21 ∨ s.cyc = 1) :
    s.ppuEvent.ifl = s.ifl ∧ s.ppuEvent.stat = s.stat := by
  unfold ppuEvent
  split
  · exact ⟨rfl, rfl⟩
  · rename_i h1
    split
    · split
      · exact ⟨startMode3_ifl s, by unfold startMode3; dsimp only; split <;> split <;> rfl⟩
      · exact ⟨rfl, rfl⟩
    · rename_i h2
      simp only [beq_iff_eq] at h1 h2
      have h3 : s.cyc = 1 := (hc.resolve_left h1).resolve_left h2
      split
      · rename_i h4; exact absurd ⟨by simpa using h4, h3⟩ h
      · exact ⟨rfl, rfl⟩

/-- `quiet` is only a shortcut: the CPU acts on what IF will read as one M-cycle later. -/
theorem iflag_eq (s : Sys) : s.iflag = s.tick.ifl := by
  unfold iflag
  split
  · rename_i h
    simp only [quiet, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
    obtain ⟨⟨ht, hs⟩, hl⟩ := h
    unfold tick
    dsimp only
    -- the timer
    generalize hT : (if (s.tac &&& 4 != 0 || s.timSt != 0) = true then _ else _ : Sys) = T
    have hq : SameQ T s := by
      rw [← hT]; split
      · exact timerTick_same { s with clk := s.clk + 1, div := s.div + 4 } _ ht
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    clear hT
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hq
    have hser : (T.serN != 0) = false := by simp [q2, hs]
    simp only [hser, Bool.false_eq_true, ite_false]
    -- the PPU
    generalize hP : (if T.lcdOn = true then _ else _ : Sys) = P
    have hp : P.ifl = s.ifl := by
      rw [← hP]
      split
      · rename_i hon
        have hon' : s.lcdOn = true := by simpa [lcdOn, q3] using hon
        rcases hl with hl | ⟨hst, hv⟩
        · simp [hon'] at hl
        · have hne : ¬(T.line = 144 ∧ T.cyc + 1 = 1) := by
            rintro ⟨a, b⟩
            have hc : s.cyc = 0 := by
              rw [← q6]; have := congrArg (· - 1) b; simpa using this
            simp [← q5, a, hc] at hv
          generalize hE : (if (T.cyc + 1 == 114 || T.cyc + 1 == 21 || T.cyc + 1 == 1) = true then _ else _ : Sys) = E
          have he : E.ifl = s.ifl ∧ E.stat = 0 := by
            rw [← hE]; split
            · rename_i hc
              have := ppuEvent_same { T with cyc := T.cyc + 1 } hne (by simpa [or_assoc] using hc)
              exact ⟨this.1.trans q1, this.2.trans (q4.trans hst)⟩
            · exact ⟨q1, q4.trans hst⟩
          split
          · rw [he.2, statUpd_zero_ifl]; exact he.1
          · exact he.1
      · exact q1
    split
    · rw [dmaTick_ifl]; exact hp.symm
    · exact hp.symm
  · rfl

/-- Flags that rose in this M-cycle too late to wake a halted CPU at the end of
the M-cycle before.  The wake-up is decided about two clocks earlier than the
dispatch.  Late are the timer, the serial port (same clock; not tested), mode 2
of lines 1-144, and mode 0 where its position within the M-cycle says so. -/
def lateIrq (s : Sys) : UInt8 :=
  if s.cyc == 0 || (s.m3late && s.cyc == s.m3i && s.line < 144) then 14 else 12

/-- The IF bits that can wake a halted CPU at the end of this M-cycle. -/
@[inline] def hflag (s : Sys) : UInt8 :=
  if s.quiet then s.ifl
  else
    let n := s.tick
    s.ifl ||| (n.ifl &&& (n.lateIrq ^^^ 0xFF))

/-! ### CPU access -/

/-- can the CPU read / write VRAM and OAM in this M-cycle, as far as the PPU goes? -/
def vramR (s : Sys) : Bool :=
  !s.lcdOn || s.line ≥ 144 || (if s.cyc < 21 then s.first || s.cyc != 20 else s.cyc ≥ s.m3v)
def vramW (s : Sys) : Bool :=
  !s.lcdOn || s.line ≥ 144 || s.cyc < 21 || s.cyc ≥ s.m3v
def oamR (s : Sys) : Bool :=
  !s.lcdOn || s.line ≥ 144 || (if s.cyc < 21 then s.first else s.cyc ≥ s.m3v)
def oamW (s : Sys) : Bool :=
  !s.lcdOn || s.line ≥ 144 ||
    (if s.cyc < 21 then s.first || s.cyc == 0 || s.cyc == 20 else s.cyc ≥ s.m3v)

/-- may the DMG OAM corruption bug strike in this M-cycle?  (Mode 2, widened by
one M-cycle on each side.) -/
def oamScan (s : Sys) : Bool := s.lcdOn && s.line < 144 && !s.first && s.cyc ≤ 21

/-- is this address on the bus the running DMA is reading from? -/
def dmaClash (s : Sys) (adr : UInt16) : Bool :=
  let vid (a : UInt16) : Bool := a ≥ 0x8000 && a < 0xA000
  adr < 0xFE00 && vid adr == vid (s.dmaSrc.toUInt16 <<< 8)

/-- audio registers and wave RAM: written values are dropped, reads are faults -/
@[inline] def isAudio (r : UInt8) : Bool :=
  (r ≥ 0x10 && r ≤ 0x26 && r != 0x15 && r != 0x1F) || (r ≥ 0x30 && r ≤ 0x3F)

/-- What an audio register reads just after boot (from mooneye `boot_hwio`).
Any such read is also a fault, so these values never matter to the checker. -/
def audioBoot : ByteArray := ⟨#[
  0x80, 0xBF, 0xF3, 0xFF, 0xBF, 0xFF, 0x3F, 0x00, 0xFF, 0xBF, 0x7F, 0xFF, 0x9F, 0xFF, 0xBF, 0xFF,
  0xFF, 0x00, 0x00, 0xBF, 0x77, 0xF3, 0xF1]⟩

/-- the FF00-FF7F registers -/
def ioRead (s : Sys) (r : UInt8) : UInt8 :=
  if r == 0x44 then s.ly
  else if r == 0x41 then
    0x80 ||| s.stat ||| (if s.coinc then 4 else 0) ||| s.mode
  else if r == 0x00 then 0xC0 ||| s.p1 ||| p1Lines s.p1 s.joy
  else if r == 0x01 then s.sb
  else if r == 0x02 then s.sc ||| 0x7E
  else if r == 0x04 then (s.div >>> 8).toUInt8
  else if r == 0x05 then s.tima
  else if r == 0x06 then s.tma
  else if r == 0x07 then s.tac ||| 0xF8
  else if r == 0x0F then s.ifl ||| 0xE0
  else if r == 0x40 then s.lcdc
  else if r == 0x42 then s.scy
  else if r == 0x43 then s.scx
  else if r == 0x45 then s.lyc
  else if r == 0x46 then s.dma
  else if r == 0x47 then s.bgp
  else if r == 0x48 then s.obp0
  else if r == 0x49 then s.obp1
  else if r == 0x4A then s.wy
  else if r == 0x4B then s.wx
  else if r ≥ 0x10 && r ≤ 0x26 then audioBoot.get! (r - 0x10).toNat
  else 0xFF    -- unmapped registers

/-- a read while OAM DMA runs -/
def dmaPeek (s : Sys) (adr : UInt16) : UInt8 :=
  if adr ≥ 0xFE00 then 0xFF
  else -- the CPU sees the byte the DMA put on the shared bus (also a fault)
    s.oam.get! (s.dmaPos.toNat - 1)

/-- value of a CPU read -/
def peek (s : Sys) (adr : UInt16) : UInt8 :=
  if s.dmaOn && adr < 0xFF00 && (adr ≥ 0xFE00 || s.dmaClash adr) then s.dmaPeek adr
  else if adr < 0x8000 then byteAt s.rom adr
  else if adr ≥ 0xFF80 then
    if adr == 0xFFFF then s.ier else byteAt s.hram (adr &&& 0x7F)
  else if adr ≥ 0xFF00 then s.ioRead adr.toUInt8
  else if adr ≥ 0xFE00 then
    if adr < 0xFEA0 then (if s.oamR then byteAt s.oam (adr &&& 0xFF) else 0xFF)
    else (if s.oamR then 0x00 else 0xFF)
  else if adr ≥ 0xC000 then byteAt s.wram (adr &&& 0x1FFF)
  else if adr < 0xA000 then (if s.vramR then byteAt s.vram (adr &&& 0x1FFF) else 0xFF)
  else 0xFF

/-- faults caused by a CPU read, except in the trivial cases -/
def readSlow (s : Sys) (adr : UInt16) : Sys :=
  if s.dmaOn && s.dmaClash adr then s.raise fDmaBus adr
  else if adr ≥ 0xFF80 then if adr == 0xFFFF then s else s.needDef adr
  else if adr ≥ 0xFF00 then
    if adr < 0xFF80 && isAudio adr.toUInt8 then s.raise fAudio adr
    else if adr == 0xFF41 && s.m3vague then s.raise fMode3 adr else s
  else if adr ≥ 0xFE00 then
    if s.oamScan then s.raise fOamBug adr
    else if adr ≥ 0xFEA0 then s.raise fUnmapped adr
    else if s.m3vague then s.raise fMode3 adr
    else if s.oamR && !s.dmaOn then s.needDef adr else s
  else if adr ≥ 0xC000 then s.needDef adr
  else if adr ≥ 0x8000 && adr < 0xA000 then
    if s.m3vague then s.raise fMode3 adr else s
  else if adr ≥ 0xA000 && adr < 0xC000 then s.raise fUnmapped adr
  else s

@[inline] def readFx (s : Sys) (adr : UInt16) : Sys :=
  if !s.dmaOn && (adr < 0x8000 ||
      (s.undefN == 0 && (adr ≥ 0xFF80 || (adr ≥ 0xC000 && adr < 0xFE00)))) then s
  else s.readSlow adr

def ioWrite (s : Sys) (r v : UInt8) : Sys :=
  if r == 0x00 then s.setJoy (v &&& 0x30) s.joy
  else if r == 0x01 then { s with sb := v }
  else if r == 0x02 then
    let s := { s with sc := v &&& 0x81 }
    if v &&& 0x81 == 0x81 then { s with serN := 8 }.raise fSerial 0xFF02
    else { s with serN := 0 }
  else if r == 0x04 then s.divReset
  else if r == 0x05 then
    -- a write in the overflow M-cycle cancels the reload; in the reload M-cycle it is lost
    if s.timSt == 2 then s else { s with tima := v, timSt := 0 }
  else if r == 0x06 then
    if s.timSt == 2 then { s with tma := v, tima := v } else { s with tma := v }
  else if r == 0x07 then
    let was := timBit s.tac s.div
    let s := { s with tac := v &&& 7 }
    if was && !timBit s.tac s.div then s.timInc else s
  else if r == 0x0F then { s with ifl := v &&& 0x1F }
  else if r == 0x40 then
    -- the sprite enable, sprite size and window bits affect the length of mode 3
    let mid := (v ^^^ s.lcdc) &&& 0x26 != 0 && s.line < 144
    if v &&& 0x80 == 0 then
      if s.lcdOn then
        let eq := s.coinc
        let s := if s.line < 144 then s.raise fLcdOff 0xFF40 else s
        { s with lcdc := v, line := 0, cyc := 0, m3i := 0, m3late := false, m3v := 0, m3u := false, first := false, lyEq := eq }
      else { s with lcdc := v }
    else if s.lcdOn then
      let s := if mid then { s with m3u := true } else s
      { s with lcdc := v }
    else
      -- switching on: the next M-cycle is M-cycle 2 of a shortened line 0
      let s := { s with lcdc := v, line := 0, cyc := 1, first := true, lyEq := false }
      s.statUpd s.stat
  else if r == 0x41 then
    -- DMG bug: for one M-cycle a write enables every source
    let s := s.statUpd 0x78
    let s := { s with stat := v &&& 0x78 }
    s.statUpd s.stat
  else if r == 0x42 then { s with scy := v }
  else if r == 0x43 then
    let mid := s.lcdOn && s.line < 144 && s.cyc ≥ 20 && s.scx != v
    let s := if mid then { s with m3u := true } else s
    { s with scx := v }
  else if r == 0x45 then
    let s := { s with lyc := v }
    s.statUpd s.stat
  else if r == 0x46 then { s with dma := v, dmaPend := 2 }
  else if r == 0x47 then { s with bgp := v }
  else if r == 0x48 then { s with obp0 := v }
  else if r == 0x49 then { s with obp1 := v }
  else if r == 0x4A then { s with wy := v }
  else if r == 0x4B then { s with wx := v }
  else s   -- LY, audio and unmapped registers

/-- a CPU write -/
def poke (s : Sys) (adr : UInt16) (v : UInt8) : Sys :=
  if s.dmaOn && adr < 0xFF00 && (adr ≥ 0xFE00 || s.dmaClash adr) then
    if adr ≥ 0xFE00 then s else s.raise fDmaBus adr
  else if adr ≥ 0xFF80 then
    if adr == 0xFFFF then { s with ier := v }
    else let s := s.define adr; { s with hram := s.hram.set! (adr &&& 0x7F).toNat v }
  else if adr ≥ 0xFF00 then s.ioWrite adr.toUInt8 v
  else if adr ≥ 0xFE00 then
    let s := if s.oamScan then s.raise fOamBug adr else if s.m3vague then s.raise fMode3 adr else s
    if adr < 0xFEA0 && s.oamW then
      let s := s.define adr
      { s with oam := s.oam.set! (adr &&& 0xFF).toNat v }
    else s
  else if adr ≥ 0xC000 then
    let s := s.define adr
    { s with wram := s.wram.set! (adr &&& 0x1FFF).toNat v }
  else if adr < 0x8000 then s     -- no mapper: writes to ROM do nothing
  else if adr < 0xA000 then
    let s := if s.m3vague then s.raise fMode3 adr else s
    if s.vramW then { s with vram := s.vram.set! (adr &&& 0x1FFF).toNat v } else s
  else s                          -- no cartridge RAM

/-- 16-bit inc/dec of a value in FE00-FEFF during mode 2 corrupts OAM -/
@[inline] def idu (s : Sys) (w : UInt16) : Sys :=
  if w ≥ 0xFE00 && w < 0xFF00 && s.oamScan then s.raise fOamBug w else s

end Sys

instance : Bus Sys where
  tick := Sys.tick
  peek := Sys.peek
  readFx := Sys.readFx
  poke := Sys.poke
  idu := Sys.idu
  ie s := s.ier
  iflag := Sys.iflag
  hflag := Sys.hflag
  ack := Sys.ack
  illegal s op := s.raise fIllegal op.toUInt16

/-- the complete machine state: CPU registers and everything on the bus -/
abbrev Machine := Core Sys

namespace Machine

/-- one instruction boundary to the next -/
def step (m : Machine) : Machine := Core.step m
/-- is the next joypad byte due? -/
@[inline] def due (m : Machine) : Bool := m.bus.clk ≥ frameLen
/-- take the next joypad byte -/
def latch (m : Machine) (b : UInt8) : Machine := m.onBus fun s => s.latch b

/-! ### Power-on -/

/-- double each bit of a nibble horizontally -/
def stretch (n : Nat) : Nat :=
  (if n.testBit 3 then 0xC0 else 0) + (if n.testBit 2 then 0x30 else 0) +
  (if n.testBit 1 then 0x0C else 0) + (if n.testBit 0 then 0x03 else 0)

/-- VRAM as the boot ROM leaves it: logo tiles made from the cartridge header,
the (R) tile, and the tile map that shows them -/
def bootVram (rom : ByteArray) : ByteArray := Id.run do
  let mut v := ByteArray.mk (Array.replicate 0x2000 0)
  for i in [0:48] do
    let b := (rom.get! (0x104 + i)).toNat
    for (k, n) in [(0, b / 16), (1, b % 16)] do
      let row := (stretch n).toUInt8
      let at' := 0x10 + 4 * (2 * i + k)   -- two rows of the low bit plane
      v := v.set! at' row
      v := v.set! (at' + 2) row
  for (i, b) in [(0, 0x3C), (1, 0x42), (2, 0xB9), (3, 0xA5), (4, 0xB9), (5, 0xA5), (6, 0x42), (7, 0x3C)] do
    v := v.set! (0x190 + 2 * i) b
  for i in [0:12] do
    v := v.set! (0x1904 + i) (i + 1).toUInt8
    v := v.set! (0x1924 + i) (i + 13).toUInt8
  return v.set! 0x1910 0x19

/-- The state at the first instruction of the cartridge, for a DMG (CPU B/C).
Work RAM, high RAM and OAM are marked as never written: on a real console they
hold random values, so reading one before writing it is a fault.  `fill` is the
value the model stores there meanwhile. -/
def powerOn (rom : ByteArray) (fill : UInt8 := 0) : Machine :=
  let mem n := ByteArray.mk (Array.replicate n fill)
  { a := 0x01, f := 0xB0, b := 0x00, c := 0x13, d := 0x00, e := 0xD8, h := 0x01, l := 0x4D
    sp := 0xFFFE, pc := 0x0100, ime := 0, halt := 0
    bus := {
      rom := rom, vram := bootVram rom, wram := mem 0x2000, oam := mem 0xA0, hram := mem 0x80
      undef := (ByteArray.mk (Array.replicate 0x2120 1)).set! 0x207F 0  -- FFFF is IE, not RAM
      undefN := 0x211F
      fault := 0
      clk := frameLen           -- the first joypad byte is due at once
      div := 0xABC8, joy := 0, p1 := 0
      sb := 0, sc := 0, serN := 0
      tima := 0, tma := 0, tac := 0, timSt := 0
      ifl := 1, ier := 0
      lcdc := 0x91, stat := 0, scy := 0, scx := 0, lyc := 0
      bgp := 0xFC, obp0 := 0, obp1 := 0, wy := 0, wx := 0
      line := 153, cyc := 99, m3i := 64, m3late := true, m3v := 64, m3u := false
      first := false, statLine := false, lyEq := false
      dma := 0xFF, dmaPend := 0, dmaSrc := 0, dmaPos := 255 } }

end Machine
end GB
