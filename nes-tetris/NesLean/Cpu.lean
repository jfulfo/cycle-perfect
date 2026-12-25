/-
  The 6502 core of the NES (2A03: no decimal mode), written against an abstract bus.

  Every CPU cycle is one bus access, and every access is "tick, then access": one call of
  `Bus.tick` is one CPU cycle of everything that is not the CPU.  So an access sees the
  hardware as it is at the end of its own cycle.

  The same definitions run on the console (`NesLean.Machine`) and on a flat 64 KB memory
  that logs every access (`tests/Sst.lean`), so the code tested against SingleStepTests
  is the code in the theorem.

  Modelled: the 151 documented opcodes except BRK.  Every other opcode calls `Bus.stop`.
-/
namespace NES

class Bus (β : Type) where
  /-- advance everything that is not the CPU by one CPU cycle -/
  tick   : β → β
  /-- the value that a CPU read of this address sees now -/
  peek   : β → UInt16 → UInt8
  /-- the side effects of a CPU read -/
  readFx : β → UInt16 → β
  /-- the side effects of a CPU read whose value is thrown away -/
  idleFx : β → UInt16 → β
  /-- a CPU write -/
  poke   : β → UInt16 → UInt8 → β
  /-- the second write of a read-modify-write instruction, one cycle after the first -/
  poke2  : β → UInt16 → UInt8 → β
  /-- the CPU meets an opcode that is not modelled -/
  stop   : β → UInt8 → β

/-- CPU registers and the rest of the machine.  `p` holds the flags NV-BDIZC. -/
structure Core (β : Type) where
  a : UInt8
  x : UInt8
  y : UInt8
  s : UInt8
  p : UInt8
  /-- 1 if the last instruction was a taken branch that stayed in its page -/
  early : UInt8
  pc : UInt16
  bus : β
deriving DecidableEq

/-! ### Opcodes -/

/-- addressing modes -/
inductive Mode | imm | zp | zpx | zpy | abs | abx | aby | inx | iny
deriving DecidableEq, Repr
/-- instructions that read memory -/
inductive RdOp | ora | and | eor | adc | sbc | cmp | lda | ldx | ldy | cpx | cpy | bit
deriving DecidableEq, Repr
/-- instructions that change memory (or A) -/
inductive MwOp | asl | rol | lsr | ror | inc | dec
deriving DecidableEq, Repr
/-- registers that can be stored -/
inductive StOp | a | x | y
deriving DecidableEq, Repr
/-- instructions without operand -/
inductive ImOp | tax | tay | txa | tya | tsx | txs | inx | iny | dex | dey | clc | sec | cli | sei | clv | cld | sed | nop
deriving DecidableEq, Repr

inductive Ins
  | rd (o : RdOp) (m : Mode)
  | st (o : StOp) (m : Mode)
  | mw (o : MwOp) (m : Mode)
  | ac (o : MwOp)
  | im (o : ImOp)
  /-- branch if `p &&& mask = want` -/
  | br (mask want : UInt8)
  | jmp | jmpi | jsr | rts | rti | pha | php | pla | plp
  /-- not modelled -/
  | no
deriving DecidableEq, Repr
instance : Inhabited Ins := ⟨.no⟩

open Ins RdOp MwOp Mode in
/-- the opcode table, 16 rows of 16 -/
def table : Array Ins := #[
  no,          rd ora inx, no, no, no,          rd ora zp,  mw asl zp,  no, php,     rd ora imm, ac asl, no, no,          rd ora abs, mw asl abs, no,
  br 0x80 0,   rd ora iny, no, no, no,          rd ora zpx, mw asl zpx, no, im .clc, rd ora aby, no,     no, no,          rd ora abx, mw asl abx, no,
  jsr,         rd and inx, no, no, rd bit zp,   rd and zp,  mw rol zp,  no, plp,     rd and imm, ac rol, no, rd bit abs,  rd and abs, mw rol abs, no,
  br 0x80 0x80,rd and iny, no, no, no,          rd and zpx, mw rol zpx, no, im .sec, rd and aby, no,     no, no,          rd and abx, mw rol abx, no,
  rti,         rd eor inx, no, no, no,          rd eor zp,  mw lsr zp,  no, pha,     rd eor imm, ac lsr, no, jmp,         rd eor abs, mw lsr abs, no,
  br 0x40 0,   rd eor iny, no, no, no,          rd eor zpx, mw lsr zpx, no, im .cli, rd eor aby, no,     no, no,          rd eor abx, mw lsr abx, no,
  rts,         rd adc inx, no, no, no,          rd adc zp,  mw ror zp,  no, pla,     rd adc imm, ac ror, no, jmpi,        rd adc abs, mw ror abs, no,
  br 0x40 0x40,rd adc iny, no, no, no,          rd adc zpx, mw ror zpx, no, im .sei, rd adc aby, no,     no, no,          rd adc abx, mw ror abx, no,
  no,          st .a inx,  no, no, st .y zp,    st .a zp,   st .x zp,   no, im .dey, no,         im .txa,no, st .y abs,   st .a abs,  st .x abs,  no,
  br 0x01 0,   st .a iny,  no, no, st .y zpx,   st .a zpx,  st .x zpy,  no, im .tya, st .a aby,  im .txs,no, no,          st .a abx,  no,         no,
  rd ldy imm,  rd lda inx, rd ldx imm, no, rd ldy zp,  rd lda zp,  rd ldx zp,  no, im .tay, rd lda imm, im .tax, no, rd ldy abs, rd lda abs, rd ldx abs, no,
  br 0x01 0x01,rd lda iny, no, no, rd ldy zpx,  rd lda zpx, rd ldx zpy, no, im .clv, rd lda aby, im .tsx, no, rd ldy abx, rd lda abx, rd ldx aby, no,
  rd cpy imm,  rd cmp inx, no, no, rd cpy zp,   rd cmp zp,  mw dec zp,  no, im .iny, rd cmp imm, im .dex, no, rd cpy abs, rd cmp abs, mw dec abs, no,
  br 0x02 0,   rd cmp iny, no, no, no,          rd cmp zpx, mw dec zpx, no, im .cld, rd cmp aby, no,     no, no,          rd cmp abx, mw dec abx, no,
  rd cpx imm,  rd sbc inx, no, no, rd cpx zp,   rd sbc zp,  mw inc zp,  no, im .inx, rd sbc imm, im .nop, no, rd cpx abs, rd sbc abs, mw inc abs, no,
  br 0x02 0x02,rd sbc iny, no, no, no,          rd sbc zpx, mw inc zpx, no, im .sed, rd sbc aby, no,     no, no,          rd sbc abx, mw inc abx, no]

@[inline] def decode (op : UInt8) : Ins := table[op.toNat]!

namespace Core
variable {β : Type} [Bus β]

@[inline] def mk16 (hi lo : UInt8) : UInt16 := (hi.toUInt16 <<< 8) ||| lo.toUInt16
@[inline] def hi (w : UInt16) : UInt8 := (w >>> 8).toUInt8
@[inline] def lo (w : UInt16) : UInt8 := w.toUInt8

/-! ### Bus access, one cycle each -/

@[inline] def read (s : Core β) (a : UInt16) : UInt8 × Core β :=
  let b := Bus.tick s.bus
  let v := Bus.peek b a
  (v, { s with bus := Bus.readFx b a })
/-- a read whose value is thrown away -/
@[inline] def idle (s : Core β) (a : UInt16) : Core β := { s with bus := Bus.idleFx (Bus.tick s.bus) a }
@[inline] def write (s : Core β) (a : UInt16) (v : UInt8) : Core β := { s with bus := Bus.poke (Bus.tick s.bus) a v }
@[inline] def write2 (s : Core β) (a : UInt16) (v : UInt8) : Core β := { s with bus := Bus.poke2 (Bus.tick s.bus) a v }
/-- the next byte of the program -/
@[inline] def fetch (s : Core β) : UInt8 × Core β :=
  let (v, s) := s.read s.pc
  (v, { s with pc := s.pc + 1 })
@[inline] def push (s : Core β) (v : UInt8) : Core β :=
  let s := s.write (0x100 ||| s.s.toUInt16) v
  { s with s := s.s - 1 }
@[inline] def pop (s : Core β) : UInt8 × Core β :=
  let s := { s with s := s.s + 1 }
  s.read (0x100 ||| s.s.toUInt16)

/-! ### Addresses -/

@[inline] def fetch16 (s : Core β) : UInt16 × Core β :=
  let (l, s) := s.fetch
  let (h, s) := s.fetch
  (mk16 h l, s)
/-- an address in the zero page plus an index; the unindexed address is read first -/
@[inline] def zpIdx (s : Core β) (i : UInt8) : UInt16 × Core β :=
  let (z, s) := s.fetch
  ((z + i).toUInt16, s.idle z.toUInt16)
/-- add an index to `h:l`.  The CPU first reads with the old high byte; if that was right
and the instruction only reads (`w = false`), this cycle is saved. -/
@[inline] def index (s : Core β) (h l i : UInt8) (w : Bool) : UInt16 × Core β :=
  let e := mk16 h l + i.toUInt16
  let q := mk16 h (l + i)
  (e, if w || q != e then s.idle q else s)

/-- The effective address.  `w`: the instruction writes. -/
@[inline] def ea (s : Core β) (m : Mode) (w : Bool) : UInt16 × Core β :=
  match m with
  | .imm => (s.pc, { s with pc := s.pc + 1 })
  | .zp  => let (z, s) := s.fetch; (z.toUInt16, s)
  | .zpx => s.zpIdx s.x
  | .zpy => s.zpIdx s.y
  | .abs => s.fetch16
  | .abx => let (l, s) := s.fetch; let (h, s) := s.fetch; s.index h l s.x w
  | .aby => let (l, s) := s.fetch; let (h, s) := s.fetch; s.index h l s.y w
  | .inx =>
    let (z, s) := s.fetch
    let s := s.idle z.toUInt16
    let z := z + s.x
    let (l, s) := s.read z.toUInt16
    let (h, s) := s.read (z + 1).toUInt16
    (mk16 h l, s)
  | .iny =>
    let (z, s) := s.fetch
    let (l, s) := s.read z.toUInt16
    let (h, s) := s.read (z + 1).toUInt16
    s.index h l s.y w

/-! ### Arithmetic -/

/-- the flags `p` with N and Z set from `v` -/
@[inline] def nz (p v : UInt8) : UInt8 := (p &&& 0x7D) ||| (v &&& 0x80) ||| (if v == 0 then 2 else 0)
@[inline] def withC (p : UInt8) (c : Bool) : UInt8 := (p &&& 0xFE) ||| (if c then 1 else 0)

@[inline] def adc (s : Core β) (v : UInt8) : Core β :=
  let r : UInt16 := s.a.toUInt16 + v.toUInt16 + (s.p &&& 1).toUInt16
  let b := r.toUInt8
  let o : UInt8 := ((s.a ^^^ b) &&& (v ^^^ b) &&& 0x80) >>> 1
  let c : UInt8 := (r >>> 8).toUInt8
  let q : UInt8 := s.p &&& 0xBE
  { s with a := b, p := nz (q ||| o ||| c) b }
@[inline] def cmp (s : Core β) (r v : UInt8) : Core β := { s with p := nz (withC s.p (r ≥ v)) (r - v) }

@[inline] def rdOp (s : Core β) (o : RdOp) (v : UInt8) : Core β :=
  match o with
  | .ora => let r := s.a ||| v; { s with a := r, p := nz s.p r }
  | .and => let r := s.a &&& v; { s with a := r, p := nz s.p r }
  | .eor => let r := s.a ^^^ v; { s with a := r, p := nz s.p r }
  | .adc => s.adc v
  | .sbc => s.adc (~~~v)
  | .cmp => s.cmp s.a v
  | .cpx => s.cmp s.x v
  | .cpy => s.cmp s.y v
  | .lda => { s with a := v, p := nz s.p v }
  | .ldx => { s with x := v, p := nz s.p v }
  | .ldy => { s with y := v, p := nz s.p v }
  | .bit => { s with p := (s.p &&& 0x3D) ||| (v &&& 0xC0) ||| (if v &&& s.a == 0 then 2 else 0) }

/-- new value and new flags -/
@[inline] def mwOp (o : MwOp) (p v : UInt8) : UInt8 × UInt8 :=
  match o with
  | .asl => let r := v <<< 1; (r, nz (withC p (v &&& 0x80 != 0)) r)
  | .rol => let r := (v <<< 1) ||| (p &&& 1); (r, nz (withC p (v &&& 0x80 != 0)) r)
  | .lsr => let r := v >>> 1; (r, nz (withC p (v &&& 1 != 0)) r)
  | .ror => let r := (v >>> 1) ||| ((p &&& 1) <<< 7); (r, nz (withC p (v &&& 1 != 0)) r)
  | .inc => let r := v + 1; (r, nz p r)
  | .dec => let r := v - 1; (r, nz p r)

@[inline] def imOp (s : Core β) (o : ImOp) : Core β :=
  match o with
  | .tax => { s with x := s.a, p := nz s.p s.a }
  | .tay => { s with y := s.a, p := nz s.p s.a }
  | .txa => { s with a := s.x, p := nz s.p s.x }
  | .tya => { s with a := s.y, p := nz s.p s.y }
  | .tsx => { s with x := s.s, p := nz s.p s.s }
  | .txs => { s with s := s.x }
  | .inx => let r := s.x + 1; { s with x := r, p := nz s.p r }
  | .iny => let r := s.y + 1; { s with y := r, p := nz s.p r }
  | .dex => let r := s.x - 1; { s with x := r, p := nz s.p r }
  | .dey => let r := s.y - 1; { s with y := r, p := nz s.p r }
  | .clc => { s with p := s.p &&& 0xFE }
  | .sec => { s with p := s.p ||| 0x01 }
  | .cli => { s with p := s.p &&& 0xFB }
  | .sei => { s with p := s.p ||| 0x04 }
  | .clv => { s with p := s.p &&& 0xBF }
  | .cld => { s with p := s.p &&& 0xF7 }
  | .sed => { s with p := s.p ||| 0x08 }
  | .nop => s

/-- sign-extend an 8-bit offset -/
@[inline] def sext (v : UInt8) : UInt16 := if v &&& 0x80 != 0 then 0xFF00 ||| v.toUInt16 else v.toUInt16

@[inline] def branch (s : Core β) (t : Bool) : Core β :=
  let (d, s) := s.fetch
  if t then
    let s := s.idle s.pc
    let n := s.pc + sext d
    if (n ^^^ s.pc) &&& 0xFF00 != 0 then { s.idle ((s.pc &&& 0xFF00) ||| (n &&& 0xFF)) with pc := n }
    else { s with pc := n, early := 1 }
  else s

/-- flags as they come back from the stack: B does not exist, bit 5 reads as 1 -/
@[inline] def unpackP (v : UInt8) : UInt8 := (v &&& 0xEF) ||| 0x20
@[inline] def stack (s : Core β) : UInt16 := 0x100 ||| s.s.toUInt16

/-- everything after the opcode fetch -/
@[specialize, inline] def exec (s : Core β) (op : UInt8) : Core β :=
  match decode op with
  | .rd o m =>
    let (a, s) := s.ea m false
    let (v, s) := s.read a
    s.rdOp o v
  | .st o m =>
    let (a, s) := s.ea m true
    s.write a (match o with | .a => s.a | .x => s.x | .y => s.y)
  | .mw o m =>
    let (a, s) := s.ea m true
    let (v, s) := s.read a
    let s := s.write a v
    let (r, p) := mwOp o s.p v
    { s with p := p }.write2 a r
  | .ac o =>
    let s := s.idle s.pc
    let (r, p) := mwOp o s.p s.a
    { s with a := r, p := p }
  | .im o => (s.idle s.pc).imOp o
  | .br mask want => s.branch (s.p &&& mask == want)
  | .jmp => let (t, s) := s.fetch16; { s with pc := t }
  | .jmpi =>
    let (q, s) := s.fetch16
    let (l, s) := s.read q
    let (h, s) := s.read ((q &&& 0xFF00) ||| ((q + 1) &&& 0xFF))
    { s with pc := mk16 h l }
  | .jsr =>
    let (l, s) := s.fetch
    let s := s.idle s.stack
    let s := s.push (hi s.pc)
    let s := s.push (lo s.pc)
    let (h, s) := s.read s.pc
    { s with pc := mk16 h l }
  | .rts =>
    let s := s.idle s.pc
    let s := s.idle s.stack
    let (l, s) := s.pop
    let (h, s) := s.pop
    let s := s.idle (mk16 h l)
    { s with pc := mk16 h l + 1 }
  | .rti =>
    let s := s.idle s.pc
    let s := s.idle s.stack
    let (f, s) := s.pop
    let (l, s) := s.pop
    let (h, s) := s.pop
    { s with p := unpackP f, pc := mk16 h l }
  | .pha => (s.idle s.pc).push s.a
  | .php => (s.idle s.pc).push (s.p ||| 0x30)
  | .pla =>
    let s := s.idle s.pc
    let s := s.idle s.stack
    let (v, s) := s.pop
    { s with a := v, p := nz s.p v }
  | .plp =>
    let s := s.idle s.pc
    let s := s.idle s.stack
    let (v, s) := s.pop
    { s with p := unpackP v }
  | .no => { s with bus := Bus.stop s.bus op }

/-- one instruction -/
@[specialize] def step (s : Core β) : Core β :=
  let (op, s) := { s with early := 0 }.fetch
  s.exec op

/-- the interrupt sequence of an NMI, 7 cycles -/
@[specialize] def nmi (s : Core β) : Core β :=
  let s := (s.idle s.pc).idle s.pc
  let s := s.push (hi s.pc)
  let s := s.push (lo s.pc)
  let s := s.push ((s.p &&& 0xEF) ||| 0x20)
  let (l, s) := s.read 0xFFFA
  let (h, s) := s.read 0xFFFB
  { s with p := s.p ||| 4, early := 0, pc := mk16 h l }

end Core
end NES
