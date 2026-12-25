/-
  The parts of an NTSC NES (NES-SGROM/SLROM board, MMC1) that a program can see, as far as
  Tetris uses them.

  POLICY.  What the game never touches is not modelled, and touching it is a FAULT: the field
  `fault` becomes non-zero and stays so, and the checker rejects the run.  Nothing is
  replaced by a guess in silence.  The faults are listed at `Fault`.

  TIME.  One tick is one CPU cycle, which is 3 picture dots.  All times are relative, so that a
  state can come back.
-/
import NesLean.Cpu
namespace NES

/-- Why the check stops.  The number is what `Sys.fault` holds. -/
inductive Fault
  | opcode      -- 1: BRK or an undocumented opcode
  | irqOpen     -- 2: the interrupt-disable flag is clear (no IRQ source is modelled)
  | read        -- 3: a read of $2000-$7FFF other than $2002, $4016, $4017 (see also `Sys.idleFx`)
  | write       -- 4: a write to $2002, $2004 or $4018-$7FFF
  | banks       -- 5: MMC1 set so that $8000-$FFFF is not the 32 KB of the ROM in order
  | vramBusy    -- 6: $2006 or $2007 used while the picture is drawn
  | vramAddr    -- 7: $2007 used with an address that drawing has changed, or below $2000
  | dmaPage     -- 8: sprite copy from an address that is not RAM
  | sample      -- 9: a sound sample is started (it would steal CPU cycles)
  | vague       -- 10: the program uses the bits of $2002 that are not modelled
  | pad         -- 11: left with right, or up with down
deriving DecidableEq, Repr
def Fault.code (f : Fault) : UInt8 := (f.ctorIdx + 1).toUInt8

/-- the state of the picture unit, the mapper and the controllers -/
structure Io where
  vram : ByteArray
  pal  : ByteArray
  oam  : ByteArray
  /-- parity of the picture -/
  odd  : UInt8
  /-- the vertical blank flag, bit 7 of $2002 -/
  vbl  : UInt8
  ctrl : UInt8
  mask : UInt8
  oamaddr : UInt8
  /-- the write toggle of $2005/$2006 -/
  w    : UInt8
  fineX : UInt8
  t    : UInt16
  /-- the video address, 0 while `vok = 0` -/
  v    : UInt16
  /-- 1: `v` is known, 0: drawing the picture has changed it since it was last set -/
  vok  : UInt8
  /- MMC1 -/
  mctl  : UInt8
  mchr0 : UInt8
  mchr1 : UInt8
  mprg  : UInt8
  msh   : UInt8
  mcnt  : UInt8
  /- controllers -/
  strobe : UInt8
  sh1 : UInt8
  sh2 : UInt8
  /-- the buttons held: A B Select Start Up Down Left Right, from bit 7 down -/
  pad : UInt8
deriving DecidableEq

/-- Everything outside the CPU.  What changes in every cycle is kept apart from `io`: this record is
rebuilt at every tick, so a small one is faster. -/
structure Sys where
  /-- 32 KB of program -/
  rom  : ByteArray
  ram  : ByteArray
  io   : Io
  /-- position in the picture: 2 + the last dot that is over, counted from line 0, dot 0 -/
  pos  : UInt32
  /-- parity of the number of CPU cycles since power-on -/
  par  : UInt8
  /-- 0: no NMI waits.  n > 0: an NMI waits, n cycles have ended since it was raised, counting
  the one in which it was raised (stops at 3) -/
  nmi  : UInt8
  /-- the rule for an interrupt after a taken branch that stays in its page: 1 = the branch
  hides it for one more cycle, 0 = it does not.  A constant; see SPEC.md. -/
  rule : UInt8
  /-- 1 when line 240 has begun: the next input byte is to be taken -/
  due : UInt8
  /-- which registers hold bits of $2002 that are not modelled: 1 = A, 2 = X, 4 = the Z flag;
  128 = the present instruction reads $2002 -/
  vague : UInt8
  /-- 0, or the first fault -/
  fault : UInt8
deriving DecidableEq

namespace Sys

@[inline] def byteAt (m : ByteArray) (i : UInt16) : UInt8 := m.get! i.toNat
@[inline] def put (m : ByteArray) (i : UInt16) (v : UInt8) : ByteArray := m.set! i.toNat v

@[inline] def raise (s : Sys) (f : Fault) : Sys := if s.fault == 0 then { s with fault := f.code } else s

/-! ### Picture timing -/

/-- `pos` at the first moment of: line 240, the blank flag set (line 241, dot 1), the flag
cleared (line 261, dot 1), and the end of the picture -/
def posDue : UInt32 := 81842
def posSet : UInt32 := 82184
def posClr : UInt32 := 89004
def posEnd : UInt32 := 89342
example : posDue.toNat = 240 * 341 + 2 ∧ posSet.toNat = 241 * 341 + 1 + 2 ∧ posClr.toNat = 261 * 341 + 1 + 2 ∧
  posEnd.toNat = 262 * 341 := by decide

@[inline] def shown (s : Sys) : Bool := s.io.mask &&& 0x18 != 0
@[inline] def inBlank (s : Sys) : Bool := posSet ≤ s.pos && s.pos < posClr
/-- the PPU is fetching: it uses the video address itself -/
@[inline] def drawing (s : Sys) : Bool := s.shown && !s.inBlank

/-- what happens from line 240 on; `s.pos` has just been moved by 3 -/
def event (s : Sys) : Sys :=
  let p := s.pos
  if p < posDue + 3 then { s with due := 1 }
  else if p < posSet then s
  else if p < posSet + 3 then
    let up := s.io.ctrl &&& 0x80 != 0
    { s with io := { s.io with vbl := 1 }, nmi := if up then 1 else s.nmi }
  else if p < posClr then s
  else if p < posClr + 3 then
    if s.shown then { s with io := { s.io with vbl := 0, v := 0, vok := 0 } } else { s with io := { s.io with vbl := 0 } }
  else if p < posEnd then s
  else -- the next picture; every second one is a dot shorter if it is shown
    let short := s.io.odd == 1 && s.shown
    { s with pos := p - (if short then posEnd - 1 else posEnd), io := { s.io with odd := s.io.odd ^^^ 1 } }

/-- one CPU cycle -/
@[inline] def tick (s : Sys) : Sys :=
  let s := { s with pos := s.pos + 3, par := s.par ^^^ 1, nmi := if s.nmi == 0 then 0 else if s.nmi < 3 then s.nmi + 1 else 3 }
  if s.pos < posDue then s else s.event

def ticks : Nat → Sys → Sys
  | 0, s => s
  | n + 1, s => ticks n s.tick

/-! ### Video memory -/

/-- MMC1 decides which half of the 2 KB a name table is in -/
@[inline] def ntIx (s : Io) (q : UInt16) : UInt16 :=
  let n : UInt16 := (q >>> 10) &&& 3
  let n : UInt16 := match s.mctl &&& 3 with
    | 0 => 0
    | 1 => 1
    | 2 => n &&& 1
    | _ => n >>> 1
  (n <<< 10) ||| (q &&& 0x3FF)
/-- four palette bytes appear twice -/
@[inline] def palIx (q : UInt16) : UInt16 := if q &&& 0x13 == 0x10 then q &&& 0x0F else q &&& 0x1F

def vramWrite (s : Sys) (d : UInt8) : Sys :=
  if s.drawing then s.raise .vramBusy
  else if s.io.vok == 0 then s.raise .vramAddr
  else
    let q := s.io.v &&& 0x3FFF
    let v := (s.io.v + (if s.io.ctrl &&& 4 != 0 then 32 else 1)) &&& 0x7FFF
    if q ≥ 0x3F00 then { s with io := { s.io with pal := put s.io.pal (palIx q) (d &&& 0x3F), v := v } }
    else if q ≥ 0x2000 then
      let i := ntIx s.io q
      { s with io := { s.io with vram := put s.io.vram i d, v := v } }
    else s.raise .vramAddr

/-! ### Writes -/

/-- $2005: scroll, two writes -/
def scroll (s : Io) (d : UInt8) : Io :=
  if s.w == 0 then { s with w := 1, fineX := d &&& 7, t := (s.t &&& (0xFFE0 : UInt16)) ||| (d >>> 3).toUInt16 }
  else { s with w := 0, t := (s.t &&& (0x8C1F : UInt16)) ||| ((d &&& 7).toUInt16 <<< 12) ||| ((d &&& 0xF8).toUInt16 <<< 2) }

def ppuWrite (s : Sys) (r : UInt16) (d : UInt8) : Sys :=
  match r with
  | 0 => -- NMI enable: raised at once if the flag is up; taken back only in the cycle in which it was raised
    let nmi := if s.io.ctrl &&& 0x80 == 0 then (if d &&& 0x80 != 0 && s.io.vbl == 1 then 1 else s.nmi)
      else if d &&& 0x80 == 0 && s.nmi == 1 then 0 else s.nmi
    { s with nmi := nmi, io := { s.io with ctrl := d, t := (s.io.t &&& (0xF3FF : UInt16)) ||| ((d &&& 3).toUInt16 <<< 10) } }
  | 1 =>
    let s := { s with io := { s.io with mask := d } }
    if s.drawing then { s with io := { s.io with v := 0, vok := 0 } } else s
  | 3 => { s with io := { s.io with oamaddr := d } }
  | 5 => { s with io := scroll s.io d }
  | 6 =>
    if s.io.w == 0 then { s with io := { s.io with w := 1, t := (s.io.t &&& (0x00FF : UInt16)) ||| ((d &&& 0x3F).toUInt16 <<< 8) } }
    else if s.drawing then s.raise .vramBusy
    else let t := (s.io.t &&& (0xFF00 : UInt16)) ||| d.toUInt16; { s with io := { s.io with w := 0, t := t, v := t, vok := 1 } }
  | 7 => s.vramWrite d
  | _ => s.raise .write

/-- sprite copy: the CPU waits 1 cycle, a second one if the next is not a read cycle, then 512.
The copy is made even if the picture is being drawn.  A real PPU then garbles the sprites; no
program can see that here, because reading $2004 is a fault. -/
def spriteCopy (s : Sys) (d : UInt8) : Sys :=
  if d ≥ 0x20 then s.raise .dmaPage else
  let page := s.ram.extract ((d &&& 7).toNat * 256) ((d &&& 7).toNat * 256 + 256)
  let at0 := s.io.oamaddr
  let oam := if at0 == 0 then page
    else (List.range 256).foldl (fun o i => o.set! ((at0.toNat + i) % 256) (page.get! i)) s.io.oam
  let s := { s with io := { s.io with oam := oam } }.tick
  ticks (if s.par == 0 then 513 else 512) s

def banksOk (mctl mprg : UInt8) : Bool :=
  if mctl &&& 8 == 0 then true else if mctl &&& 4 == 0 then mprg &&& 1 == 1 else mprg &&& 1 == 0

/-- the serial port of MMC1: five writes, low bit first; bit 7 resets it -/
def mapperPort (s : Io) (a : UInt16) (d : UInt8) : Io :=
  if d &&& 0x80 != 0 then { s with msh := 0, mcnt := 0, mctl := s.mctl ||| 0x0C }
  else
    let r := s.msh ||| ((d &&& 1) <<< s.mcnt)
    if s.mcnt < 4 then { s with msh := r, mcnt := s.mcnt + 1 }
    else match (a >>> 13) &&& 3 with
      | 0 => { s with msh := 0, mcnt := 0, mctl := r }
      | 1 => { s with msh := 0, mcnt := 0, mchr0 := r }
      | 2 => { s with msh := 0, mcnt := 0, mchr1 := r }
      | _ => { s with msh := 0, mcnt := 0, mprg := r }
def mapperWrite (s : Sys) (a : UInt16) (d : UInt8) : Sys :=
  let s := { s with io := mapperPort s.io a d }
  if banksOk s.io.mctl s.io.mprg then s else s.raise .banks

def ioWrite (s : Sys) (a : UInt16) (d : UInt8) : Sys :=
  if a < 0x4000 then s.ppuWrite (a &&& 7) d
  -- the sound registers change nothing a program can see: $4015 cannot be read, no sample plays, IRQs are masked
  else if a < 0x4014 then s
  else if a == 0x4014 then s.spriteCopy d
  else if a == 0x4015 then if d &&& 0x10 != 0 then s.raise .sample else s
  else if a == 0x4016 then
    if s.io.strobe == 1 && d &&& 1 == 0 then { s with io := { s.io with sh1 := s.io.pad, sh2 := 0, strobe := 0 } }
    else { s with io := { s.io with strobe := d &&& 1 } }
  else if a == 0x4017 then s
  else s.raise .write

@[inline] def poke (s : Sys) (a : UInt16) (d : UInt8) : Sys :=
  if a < 0x2000 then { s with ram := put s.ram (a &&& 0x7FF) d }
  else if a ≥ 0x8000 then s.mapperWrite a d
  else s.ioWrite a d
/-- MMC1 ignores a write in the cycle after a write -/
@[inline] def poke2 (s : Sys) (a : UInt16) (d : UInt8) : Sys := if a ≥ 0x8000 then s else s.poke a d

/-! ### Reads -/

def ioPeek (s : Sys) (a : UInt16) : UInt8 :=
  if a < 0x4000 then
    -- a read in the very dot in which the flag goes up still sees it down; bits 0-6: see `vague`
    if a &&& 7 == 2 && s.pos != posSet then s.io.vbl <<< 7 else 0
  else if a == 0x4016 then (0x40 : UInt8) ||| ((if s.io.strobe == 1 then s.io.pad else s.io.sh1) >>> 7)
  else if a == 0x4017 then (0x40 : UInt8) ||| (if s.io.strobe == 1 then (0 : UInt8) else s.io.sh2 >>> 7)
  else 0
def ioReadFx (s : Sys) (a : UInt16) : Sys :=
  if a < 0x4000 then
    if a &&& 7 == 2 then -- clears the flag, and an NMI raised in this very cycle is lost
      { s with io := { s.io with vbl := 0, w := 0 }, nmi := if s.nmi == 1 then 0 else s.nmi, vague := s.vague ||| 128 }
    else s.raise .read
  else if a == 0x4016 then if s.io.strobe == 1 then s else { s with io := { s.io with sh1 := (s.io.sh1 <<< 1) ||| 1 } }
  else if a == 0x4017 then if s.io.strobe == 1 then s else { s with io := { s.io with sh2 := (s.io.sh2 <<< 1) ||| 1 } }
  else s.raise .read

@[inline] def peek (s : Sys) (a : UInt16) : UInt8 :=
  if a < 0x2000 then byteAt s.ram (a &&& 0x7FF)
  else if a ≥ 0x8000 then byteAt s.rom (a &&& 0x7FFF)
  else s.ioPeek a
@[inline] def readFx (s : Sys) (a : UInt16) : Sys :=
  if a < 0x2000 then s else if a ≥ 0x8000 then s else s.ioReadFx a
/-- `STA (zp),Y` reads its address before it writes.  On the write-only registers $4000-$4014 that
read does nothing, and its value (whatever is on the bus) is not used. -/
@[inline] def idleFx (s : Sys) (a : UInt16) : Sys :=
  if a < 0x2000 then s else if a ≥ 0x8000 then s else if 0x4000 ≤ a && a ≤ 0x4014 then s else s.ioReadFx a

end Sys

instance : Bus Sys where
  tick := Sys.tick
  peek := Sys.peek
  readFx := Sys.readFx
  idleFx := Sys.idleFx
  poke := Sys.poke
  poke2 := Sys.poke2
  stop s _ := s.raise .opcode

abbrev Machine := Core Sys

namespace Machine

/-! ### The bits of $2002 that are not modelled

Bits 5 and 6 (sprite overflow and sprite 0) need the whole picture, bits 0-4 are what is left on the
bus.  The model reads them as 0 and follows them: `vague` says which registers may hold them.  Using
such a register is a fault, except for bit 7 and the N flag, which are right. -/

/-- registers read by an instruction: 1 = A, 2 = X, 4 = Z.  (Bit 7 of A and the N flag do not count.) -/
def uses : Ins → UInt8
  | .rd o m => (match o with | .lda | .ldx | .ldy => 0 | .cpx => 2 | .cpy => 0 | _ => 1) |||
      (match m with | .zpx | .abx | .inx => 2 | _ => 0)
  | .st o m => (match o with | .a => 1 | .x => 2 | .y => 0) ||| (match m with | .zpx | .abx | .inx => 2 | _ => 0)
  | .mw _ m => match m with | .zpx | .abx => 2 | _ => 0
  | .ac _ => 1
  | .im o => match o with | .tax | .tay => 1 | .txa | .txs | .inx | .dex => 2 | _ => 0
  | .br m _ => if m == 2 then 4 else 0
  | .pha => 1
  | .php => 4
  | _ => 0
/-- registers that it overwrites -/
def sets : Ins → UInt8
  | .rd o _ => match o with | .lda => 5 | .ldx => 6 | .cpx | .cpy | .bit | .cmp | .ldy => 4 | _ => 5
  | .mw .. => 4
  | .ac _ => 5
  | .im o => match o with | .tax | .tsx | .inx | .dex => 6 | .txa | .tya => 5 | .tay | .iny | .dey => 4 | _ => 0
  | .pla => 5
  | .plp | .rti => 4
  | _ => 0

/-- before an instruction, if some register is vague -/
def checkVague (m : Machine) : Machine :=
  let op := m.bus.peek m.pc
  let i := decode op
  if op == 0x29 && m.bus.peek (m.pc + 1) &&& 0x7F == 0 then -- AND #$80 or AND #0 keeps nothing vague
    { m with bus := { m.bus with vague := m.bus.vague &&& ~~~5 } }
  else if uses i &&& m.bus.vague != 0 then { m with bus := m.bus.raise .vague }
  else { m with bus := { m.bus with vague := m.bus.vague &&& ~~~(sets i) } }

/-- after an instruction that read $2002: it must have been LDA $2002 or LDX $2002 -/
def markVague (m : Machine) (op : UInt8) : Machine :=
  if op == 0xAD then { m with bus := { m.bus with vague := (m.bus.vague &&& 2) ||| 5 } }
  else if op == 0xAE then { m with bus := { m.bus with vague := (m.bus.vague &&& 1) ||| 6 } }
  else { m with bus := m.bus.raise .vague }

/-- One step: an instruction, or the start of an NMI.  An NMI is taken if it was raised before the
last cycle of the instruction before (one cycle earlier still after some branches, if `rule = 1`). -/
def step (m : Machine) : Machine :=
  if m.p &&& 4 == 0 then { m with bus := m.bus.raise .irqOpen }
  else if m.bus.nmi ≥ 2 + (m.early &&& m.bus.rule) then
    if m.bus.vague &&& 7 != 0 then { m with bus := m.bus.raise .vague }
    else Core.nmi { m with bus := { m.bus with nmi := 0 } }
  else if m.bus.vague == 0 then
    let pc := m.pc
    let m := Core.step m
    if m.bus.vague == 0 then m else markVague m (m.bus.peek pc)
  else
    let m := checkVague m
    let pc := m.pc
    let m := Core.step m
    if m.bus.vague &&& 128 == 0 then m else markVague m (m.bus.peek pc)

/-! ### Input and power-on -/

def due (m : Machine) : Bool := m.bus.due == 1
/-- take an input byte -/
def latch (m : Machine) (i : UInt8) : Machine :=
  let m := { m with bus := { m.bus with io := { m.bus.io with pad := i }, due := 0 } }
  if i &&& 3 == 3 || i &&& 12 == 12 then { m with bus := m.bus.raise .pad } else m

/-- Power-on: RAM from `ram`, the first instruction after the 8 cycles of the reset sequence.
`align` = 1 is the position that Mesen uses without randomisation; 0 and 2 move the picture by a dot.
`par`, `vbl`: a real console starts with either parity of the sprite-copy cycles, and with the blank flag up or down; 0, 0
is what Mesen does.  The other registers as in SPEC.md. -/
def powerOn (rom ram : ByteArray) (rule : UInt8) (align : UInt8) (par : UInt8 := 0) (vbl : UInt8 := 0) : Machine :=
  let z (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩
  let b : Sys := {
    rom, ram, rule, pos := 27 + 1 - align.toUInt32, par := par, nmi := 0, due := 1, vague := 0, fault := 0
    io := {
      vram := z 2048, pal := z 32, oam := z 256, odd := 0, vbl := vbl
      ctrl := 0, mask := 0, oamaddr := 0, w := 0, fineX := 0, t := 0, v := 0, vok := 0
      mctl := 0x0C, mchr0 := 0, mchr1 := 0, mprg := 0, msh := 0, mcnt := 0, strobe := 0, sh1 := 0, sh2 := 0, pad := 0 } }
  { a := 0, x := 0, y := 0, s := 0xFD, p := 0x24, early := 0, pc := Core.mk16 (b.peek 0xFFFD) (b.peek 0xFFFC), bus := b }

end Machine
end NES
