/-
  The Sharp SM83 CPU core, written against an abstract bus.

  One call of `Bus.tick` is one M-cycle (4 clocks) of everything that is not
  the CPU.  Every CPU memory access is "tick, then access", so an access sees
  the hardware at the end of its own M-cycle.

  The same definitions run (a) on the real machine (`GBLean.Machine`) and
  (b) on a flat 64 KB RAM that logs bus activity (`checks/SM83Test.lean`), so
  the code tested against SingleStepTests is the code in the theorem.
-/
namespace GB

class Bus (β : Type) where
  /-- advance all non-CPU hardware by one M-cycle -/
  tick    : β → β
  /-- the value a CPU read of this address sees now -/
  peek    : β → UInt16 → UInt8
  /-- side effects of a CPU read (only used to record faults) -/
  readFx  : β → UInt16 → β
  /-- a CPU write -/
  poke    : β → UInt16 → UInt8 → β
  /-- the 16-bit inc/dec unit puts this address on the bus (OAM bug detection) -/
  idu     : β → UInt16 → β
  /-- the IE register -/
  ie      : β → UInt8
  /-- the IF bits (low 5) on which the CPU decides, at the end of the current
  M-cycle, whether to take an interrupt -/
  iflag   : β → UInt8
  /-- the IF bits that can wake a halted CPU at the end of the current M-cycle -/
  hflag   : β → UInt8
  /-- clear the IF bits in this mask -/
  ack     : β → UInt8 → β
  /-- an opcode with no modelled behaviour (undefined opcode, or STOP) -/
  illegal : β → UInt8 → β

structure Core (β : Type) where
  a : UInt8
  f : UInt8
  b : UInt8
  c : UInt8
  d : UInt8
  e : UInt8
  h : UInt8
  l : UInt8
  /-- 0 = interrupts off, 1 = on, 2 = EI executed, on after the next instruction -/
  ime : UInt8
  /-- 0 = running, 1 = halted, 2 = halt bug: the next opcode fetch does not advance PC -/
  halt : UInt8
  sp : UInt16
  pc : UInt16
  bus : β
deriving DecidableEq

namespace Core
variable {β : Type} [Bus β]

@[inline] def mk16 (hi lo : UInt8) : UInt16 := (hi.toUInt16 <<< 8) ||| lo.toUInt16
@[inline] def hi (w : UInt16) : UInt8 := (w >>> 8).toUInt8
@[inline] def lo (w : UInt16) : UInt8 := w.toUInt8
/-- sign-extend an 8-bit offset -/
@[inline] def sext (v : UInt8) : UInt16 :=
  if v &&& 0x80 != 0 then 0xFF00 ||| v.toUInt16 else v.toUInt16
@[inline] def flags (z n h c : Bool) : UInt8 :=
  (if z then 0x80 else 0) ||| (if n then 0x40 else 0) |||
  (if h then 0x20 else 0) ||| (if c then 0x10 else 0)

@[inline] def bc (s : Core β) : UInt16 := mk16 s.b s.c
@[inline] def de (s : Core β) : UInt16 := mk16 s.d s.e
@[inline] def hl (s : Core β) : UInt16 := mk16 s.h s.l
@[inline] def af (s : Core β) : UInt16 := mk16 s.a s.f
@[inline] def setBC (s : Core β) (w : UInt16) : Core β := { s with b := hi w, c := lo w }
@[inline] def setDE (s : Core β) (w : UInt16) : Core β := { s with d := hi w, e := lo w }
@[inline] def setHL (s : Core β) (w : UInt16) : Core β := { s with h := hi w, l := lo w }
@[inline] def setAF (s : Core β) (w : UInt16) : Core β := { s with a := hi w, f := lo w &&& 0xF0 }

@[inline] def fZ (s : Core β) : Bool := s.f &&& 0x80 != 0
@[inline] def fN (s : Core β) : Bool := s.f &&& 0x40 != 0
@[inline] def fH (s : Core β) : Bool := s.f &&& 0x20 != 0
@[inline] def fC (s : Core β) : Bool := s.f &&& 0x10 != 0

/-- apply a function to the bus -/
@[inline] def onBus (s : Core β) (g : β → β) : Core β :=
  match s with
  | { a, f, b, c, d, e, h, l, ime, halt, sp, pc, bus } =>
    { a, f, b, c, d, e, h, l, ime, halt, sp, pc, bus := g bus }

/-- an M-cycle with no memory access -/
@[inline] def idle (s : Core β) : Core β := s.onBus Bus.tick
/-- an M-cycle reading `adr`; the value read is then available as `s.peek adr` -/
@[specialize] def rd (s : Core β) (adr : UInt16) : Core β :=
  s.onBus fun u => Bus.readFx (Bus.tick u) adr
/-- the value of the read just performed -/
@[inline] def peek (s : Core β) (adr : UInt16) : UInt8 := Bus.peek s.bus adr
/-- an M-cycle writing `v` to `adr` -/
@[specialize] def wr (s : Core β) (adr : UInt16) (v : UInt8) : Core β :=
  s.onBus fun u => Bus.poke (Bus.tick u) adr v
/-- the inc/dec unit handles `w` in the current M-cycle -/
@[inline] def idu (s : Core β) (w : UInt16) : Core β := s.onBus fun u => Bus.idu u w

/-- read the byte at PC and advance PC, one M-cycle -/
@[inline] def imm (s : Core β) (k : UInt8 → Core β → Core β) : Core β :=
  let s := s.rd s.pc
  let v := s.peek s.pc
  k v { s with pc := s.pc + 1 }
/-- read a little-endian word at PC, two M-cycles -/
@[inline] def imm16 (s : Core β) (k : UInt16 → Core β → Core β) : Core β :=
  s.imm fun l s => s.imm fun h s => k (mk16 h l) s
/-- read a byte, one M-cycle -/
@[inline] def read (s : Core β) (adr : UInt16) (k : UInt8 → Core β → Core β) : Core β :=
  let s := s.rd adr
  let v := s.peek adr
  k v s

/-- push a word: two M-cycles, high byte first -/
@[specialize] def push (s : Core β) (w : UInt16) : Core β :=
  let s := s.idu s.sp
  let s := { s with sp := s.sp - 1 }
  let s := s.wr s.sp (hi w)
  let s := s.idu s.sp
  let s := { s with sp := s.sp - 1 }
  s.wr s.sp (lo w)
/-- pop a word: two M-cycles, low byte first -/
@[inline] def pop (s : Core β) (k : UInt16 → Core β → Core β) : Core β :=
  s.read s.sp fun l s =>
  let s := s.idu s.sp
  let s := { s with sp := s.sp + 1 }
  s.read s.sp fun h s =>
  let s := s.idu s.sp
  let s := { s with sp := s.sp + 1 }
  k (mk16 h l) s

/-! ### Arithmetic -/

/-- add with carry-in: result and flags -/
@[inline] def add8 (x y : UInt8) (cin : Bool) : UInt8 × UInt8 :=
  let ci : UInt16 := if cin then 1 else 0
  let r := x.toUInt16 + y.toUInt16 + ci
  let hr := (x &&& 0xF).toUInt16 + (y &&& 0xF).toUInt16 + ci
  (r.toUInt8, flags (r.toUInt8 == 0) false (hr > 0xF) (r > 0xFF))
/-- subtract with borrow-in: result and flags -/
@[inline] def sub8 (x y : UInt8) (cin : Bool) : UInt8 × UInt8 :=
  let ci : UInt16 := if cin then 1 else 0
  let r := x.toUInt16 - y.toUInt16 - ci
  let hr := (x &&& 0xF).toUInt16 - (y &&& 0xF).toUInt16 - ci
  (r.toUInt8, flags (r.toUInt8 == 0) true (hr > 0xF) (r > 0xFF))

/-- the eight accumulator operations: ADD ADC SUB SBC AND XOR OR CP -/
@[specialize] def alu (s : Core β) (y : UInt8) (v : UInt8) : Core β :=
  if y == 0 then let (r, f) := add8 s.a v false; { s with a := r, f := f }
  else if y == 1 then let (r, f) := add8 s.a v s.fC; { s with a := r, f := f }
  else if y == 2 then let (r, f) := sub8 s.a v false; { s with a := r, f := f }
  else if y == 3 then let (r, f) := sub8 s.a v s.fC; { s with a := r, f := f }
  else if y == 4 then let r := s.a &&& v; { s with a := r, f := flags (r == 0) false true false }
  else if y == 5 then let r := s.a ^^^ v; { s with a := r, f := flags (r == 0) false false false }
  else if y == 6 then let r := s.a ||| v; { s with a := r, f := flags (r == 0) false false false }
  else let (_, f) := sub8 s.a v false; { s with f := f }

/-- flags of INC r: carry is kept -/
@[inline] def incF (f r : UInt8) : UInt8 :=
  (f &&& 0x10) ||| flags (r == 0) false (r &&& 0xF == 0) false
/-- flags of DEC r: carry is kept -/
@[inline] def decF (f r : UInt8) : UInt8 :=
  (f &&& 0x10) ||| flags (r == 0) true (r &&& 0xF == 0xF) false

/-- the eight rotates/shifts of the CB page: RLC RRC RL RR SLA SRA SWAP SRL -/
def rot (y v : UInt8) (cin : Bool) : UInt8 × Bool :=
  let ci : UInt8 := if cin then 1 else 0
  let hiB := v &&& 0x80 != 0
  let loB := v &&& 1 != 0
  if y == 0 then ((v <<< 1) ||| (v >>> 7), hiB)
  else if y == 1 then ((v >>> 1) ||| (v <<< 7), loB)
  else if y == 2 then ((v <<< 1) ||| ci, hiB)
  else if y == 3 then ((v >>> 1) ||| (ci <<< 7), loB)
  else if y == 4 then (v <<< 1, hiB)
  else if y == 5 then ((v >>> 1) ||| (v &&& 0x80), loB)
  else if y == 6 then ((v <<< 4) ||| (v >>> 4), false)
  else (v >>> 1, loB)

/-- decimal adjust -/
def daa (a f : UInt8) : UInt8 × UInt8 :=
  let n := f &&& 0x40 != 0
  let h := f &&& 0x20 != 0
  let c := f &&& 0x10 != 0
  if n then
    let adj : UInt8 := (if h then 0x06 else 0) + (if c then 0x60 else 0)
    let r := a - adj
    (r, flags (r == 0) true false c)
  else
    let lo := h || (a &&& 0xF) > 9
    let up := c || a > 0x99
    let adj : UInt8 := (if lo then 0x06 else 0) + (if up then 0x60 else 0)
    let r := a + adj
    (r, flags (r == 0) false false up)

/-- SP + signed offset: result and flags (flags come from the low byte) -/
@[inline] def spOff (sp : UInt16) (e : UInt8) : UInt16 × UInt8 :=
  let hc := (sp &&& 0xF) + (e.toUInt16 &&& 0xF) > 0xF
  let cc := (sp &&& 0xFF) + e.toUInt16 > 0xFF
  (sp + sext e, flags false false hc cc)

/-! ### Operand decoding -/

/-- register operand 0..5,7 = B C D E H L A (6 = (HL) is handled by callers) -/
@[inline] def getR (s : Core β) (r : UInt8) : UInt8 :=
  if r == 0 then s.b else if r == 1 then s.c else if r == 2 then s.d
  else if r == 3 then s.e else if r == 4 then s.h else if r == 5 then s.l else s.a
@[specialize] def setR (s : Core β) (r v : UInt8) : Core β :=
  if r == 0 then { s with b := v } else if r == 1 then { s with c := v }
  else if r == 2 then { s with d := v } else if r == 3 then { s with e := v }
  else if r == 4 then { s with h := v } else if r == 5 then { s with l := v }
  else { s with a := v }
/-- register-pair operand BC DE HL SP -/
@[inline] def getRP (s : Core β) (p : UInt8) : UInt16 :=
  if p == 0 then s.bc else if p == 1 then s.de else if p == 2 then s.hl else s.sp
@[inline] def setRP (s : Core β) (p : UInt8) (w : UInt16) : Core β :=
  if p == 0 then s.setBC w else if p == 1 then s.setDE w
  else if p == 2 then s.setHL w else { s with sp := w }
/-- condition NZ Z NC C -/
@[inline] def cond (s : Core β) (y : UInt8) : Bool :=
  if y == 0 then !s.fZ else if y == 1 then s.fZ else if y == 2 then !s.fC else s.fC

/-! ### Instructions.  The opcode fetch M-cycle has already happened. -/

@[specialize] def illegal (s : Core β) (op : UInt8) : Core β :=
  s.onBus fun u => Bus.illegal u op

/-- relative jump, after the offset byte was read -/
@[inline] def jrTo (s : Core β) (off : UInt8) : Core β :=
  let s := s.idle
  { s with pc := s.pc + sext off }

/-- opcodes 00-3F -/
@[specialize] def exec0 (s : Core β) (op : UInt8) : Core β :=
  let z := op &&& 7
  let y := (op >>> 3) &&& 7
  let p := (op >>> 4) &&& 3
  let q := op &&& 8 != 0
  if z == 0 then
    if y >= 4 then
      s.imm fun off s => if s.cond (y - 4) then s.jrTo off else s
    else if y == 0 then s
    else if y == 1 then
      s.imm16 fun nn s => (s.wr nn (lo s.sp)).wr (nn + 1) (hi s.sp)
    else if y == 2 then s.illegal op
    else s.imm fun off s => s.jrTo off
  else if z == 1 then
    if q then
      let s := s.idle
      let x := s.hl
      let w := s.getRP p
      let r := x.toUInt32 + w.toUInt32
      let hc := (x &&& 0xFFF) + (w &&& 0xFFF) > 0xFFF
      let f := (s.f &&& 0x80) ||| flags false false hc (r > 0xFFFF)
      let s := s.setHL r.toUInt16
      { s with f := f }
    else s.imm16 fun nn s => s.setRP p nn
  else if z == 2 then
    if p == 0 then
      if q then s.read s.bc fun v s => { s with a := v } else s.wr s.bc s.a
    else if p == 1 then
      if q then s.read s.de fun v s => { s with a := v } else s.wr s.de s.a
    else
      let adr := s.hl
      let adr' := if p == 2 then adr + 1 else adr - 1
      let s := if q then s.read adr fun v s => { s with a := v } else s.wr adr s.a
      let s := s.idu adr
      s.setHL adr'
  else if z == 3 then
    let s := s.idle
    let w := s.getRP p
    let s := s.idu w
    s.setRP p (if q then w - 1 else w + 1)
  else if z == 4 then
    if y == 6 then
      let adr := s.hl
      s.read adr fun v s =>
        let r := v + 1
        let s := { s with f := incF s.f r }
        s.wr adr r
    else
      let r := s.getR y + 1
      let s := { s with f := incF s.f r }
      s.setR y r
  else if z == 5 then
    if y == 6 then
      let adr := s.hl
      s.read adr fun v s =>
        let r := v - 1
        let s := { s with f := decF s.f r }
        s.wr adr r
    else
      let r := s.getR y - 1
      let s := { s with f := decF s.f r }
      s.setR y r
  else if z == 6 then
    s.imm fun v s => if y == 6 then s.wr s.hl v else s.setR y v
  else
    if y <= 3 then
      let (r, c) := rot y s.a s.fC
      { s with a := r, f := flags false false false c }
    else if y == 4 then let (r, f) := daa s.a s.f; { s with a := r, f := f }
    else if y == 5 then { s with a := s.a ^^^ 0xFF, f := s.f ||| 0x60 }
    else if y == 6 then { s with f := (s.f &&& 0x80) ||| 0x10 }
    else { s with f := (s.f &&& 0x80) ||| ((s.f &&& 0x10) ^^^ 0x10) }

/-- HALT.  With an enabled interrupt already requested and IME off, the CPU
does not halt and the next opcode fetch fails to advance PC.  After `EI; HALT`
in that situation the interrupt is taken and returns to the HALT itself. -/
@[specialize] def doHalt (s : Core β) : Core β :=
  let pend := Bus.ie s.bus &&& Bus.iflag s.bus &&& 0x1F
  if pend == 0 || s.ime == 1 then { s with halt := 1 }
  else if s.ime == 2 then { s with pc := s.pc - 1 }
  else { s with halt := 2 }

/-- opcodes 40-7F: LD r,r' and HALT -/
@[specialize] def execLd (s : Core β) (op : UInt8) : Core β :=
  let z := op &&& 7
  let y := (op >>> 3) &&& 7
  if z == 6 then
    if y == 6 then s.doHalt
    else s.read s.hl fun v s => s.setR y v
  else if y == 6 then s.wr s.hl (s.getR z)
  else s.setR y (s.getR z)

/-- opcodes 80-BF: accumulator operation on a register or (HL) -/
@[specialize] def execAlu (s : Core β) (op : UInt8) : Core β :=
  let z := op &&& 7
  let y := (op >>> 3) &&& 7
  if z == 6 then s.read s.hl fun v s => s.alu y v
  else s.alu y (s.getR z)

/-- the CB page.  The CB prefix has been fetched, the second byte is `op`. -/
@[specialize] def execCB (s : Core β) (op : UInt8) : Core β :=
  let z := op &&& 7
  let y := (op >>> 3) &&& 7
  let x := op >>> 6
  let bit : UInt8 := 1 <<< y
  if x == 1 then
    let s' (s : Core β) (v : UInt8) : Core β :=
      { s with f := (s.f &&& 0x10) ||| flags (v &&& bit == 0) false true false }
    if z == 6 then s.read s.hl fun v s => s' s v else s' s (s.getR z)
  else if z == 6 then
    let adr := s.hl
    s.read adr fun v s =>
      if x == 0 then
        let (r, c) := rot y v s.fC
        let s := { s with f := flags (r == 0) false false c }
        s.wr adr r
      else s.wr adr (if x == 2 then v &&& (bit ^^^ 0xFF) else v ||| bit)
  else
    let v := s.getR z
    if x == 0 then
      let (r, c) := rot y v s.fC
      let s := { s with f := flags (r == 0) false false c }
      s.setR z r
    else s.setR z (if x == 2 then v &&& (bit ^^^ 0xFF) else v ||| bit)

/-- opcodes C0-FF -/
@[specialize] def execC (s : Core β) (op : UInt8) : Core β :=
  let z := op &&& 7
  let y := (op >>> 3) &&& 7
  let p := (op >>> 4) &&& 3
  let q := op &&& 8 != 0
  if z == 0 then
    if y <= 3 then
      let s := s.idle
      if s.cond y then s.pop fun w s => let s := s.idle; { s with pc := w } else s
    else if y == 4 then s.imm fun n s => s.wr (0xFF00 ||| n.toUInt16) s.a
    else if y == 6 then
      s.imm fun n s => s.read (0xFF00 ||| n.toUInt16) fun v s => { s with a := v }
    else if y == 5 then
      s.imm fun n s =>
        let s := s.idle
        let s := s.idle
        let (w, f) := spOff s.sp n
        { s with sp := w, f := f }
    else
      s.imm fun n s =>
        let s := s.idle
        let (w, f) := spOff s.sp n
        let s := s.setHL w
        { s with f := f }
  else if z == 1 then
    if !q then
      s.pop fun w s =>
        if p == 0 then s.setBC w else if p == 1 then s.setDE w
        else if p == 2 then s.setHL w else s.setAF w
    else if p == 0 then s.pop fun w s => let s := s.idle; { s with pc := w }
    else if p == 1 then s.pop fun w s => let s := s.idle; { s with pc := w, ime := 1 }
    else if p == 2 then { s with pc := s.hl }
    else
      let s := s.idle
      { s with sp := s.hl }
  else if z == 2 then
    if y <= 3 then
      s.imm16 fun nn s => if s.cond y then let s := s.idle; { s with pc := nn } else s
    else if y == 4 then s.wr (0xFF00 ||| s.c.toUInt16) s.a
    else if y == 5 then s.imm16 fun nn s => s.wr nn s.a
    else if y == 6 then s.read (0xFF00 ||| s.c.toUInt16) fun v s => { s with a := v }
    else s.imm16 fun nn s => s.read nn fun v s => { s with a := v }
  else if z == 3 then
    if y == 0 then s.imm16 fun nn s => let s := s.idle; { s with pc := nn }
    else if y == 1 then s.imm fun op s => s.execCB op
    else if y == 6 then { s with ime := 0 }
    else if y == 7 then if s.ime == 1 then s else { s with ime := 2 }
    else s.illegal op
  else if z == 4 then
    if y <= 3 then
      s.imm16 fun nn s =>
        if s.cond y then
          let s := s.idle
          let s := s.push s.pc
          { s with pc := nn }
        else s
    else s.illegal op
  else if z == 5 then
    if !q then
      let s := s.idle
      s.push (if p == 0 then s.bc else if p == 1 then s.de else if p == 2 then s.hl else s.af)
    else if p == 0 then
      s.imm16 fun nn s =>
        let s := s.idle
        let s := s.push s.pc
        { s with pc := nn }
    else s.illegal op
  else if z == 6 then s.imm fun v s => s.alu y v
  else
    let s := s.idle
    let s := s.push s.pc
    { s with pc := (op &&& 0x38).toUInt16 }

@[specialize] def exec (s : Core β) (op : UInt8) : Core β :=
  if op < 0x40 then s.exec0 op
  else if op < 0x80 then s.execLd op
  else if op < 0xC0 then s.execAlu op
  else s.execC op

/-- fetch and execute one instruction -/
@[specialize] def instr (s : Core β) : Core β :=
  let ei := s.ime == 2
  let s := s.rd s.pc
  let op := s.peek s.pc
  let s := if s.halt == 2 then { s with halt := 0 } else { s with pc := s.pc + 1 }
  let s := s.exec op
  -- EI takes effect after the instruction that follows it
  if ei && s.ime == 2 then { s with ime := 1 } else s

/-- interrupt dispatch, five M-cycles.  IE is sampled after the high byte of
PC is pushed, IF after the low byte; if nothing is left pending PC becomes 0. -/
@[specialize] def dispatch (s : Core β) : Core β :=
  let s := s.idle
  let s := s.idle
  let s := s.idu s.sp
  let s := { s with sp := s.sp - 1 }
  let s := s.wr s.sp (hi s.pc)
  let en := Bus.ie s.bus
  let s := s.idu s.sp
  let s := { s with sp := s.sp - 1 }
  let s := s.wr s.sp (lo s.pc)
  let pend := en &&& Bus.iflag s.bus &&& 0x1F
  let (mask, vec) : UInt8 × UInt16 :=
    if pend &&& 1 != 0 then (1, 0x40)
    else if pend &&& 2 != 0 then (2, 0x48)
    else if pend &&& 4 != 0 then (4, 0x50)
    else if pend &&& 8 != 0 then (8, 0x58)
    else if pend &&& 16 != 0 then (16, 0x60)
    else (0, 0)
  let s := s.onBus fun u => Bus.ack u mask
  let s := s.idle
  { s with pc := vec, ime := 0 }

/-- One step: from one instruction boundary to the next.
A step is an interrupt dispatch, one instruction, or one M-cycle of HALT. -/
@[specialize] def step (s : Core β) : Core β :=
  if s.halt == 1 && Bus.ie s.bus &&& Bus.hflag s.bus &&& 0x1F == 0 then s.idle
  else
    let pend := Bus.ie s.bus &&& Bus.iflag s.bus &&& 0x1F
    let s := if s.halt == 1 then { s with halt := 0 } else s
    if pend != 0 && s.ime == 1 then s.dispatch else s.instr

end Core
end GB
