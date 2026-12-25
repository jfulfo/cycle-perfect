/-!
# An executable model of the 6502 family CPU (NMOS, documented instructions), with decimal mode

One call of `step` executes one whole instruction.  Cycle counts and the dummy bus accesses of the real
chip are not modelled.  Bytes, addresses and the stack pointer are plain natural numbers.  Memory is any
type with a `Bus` instance.  
Copied from the Dragster project next door (`dragster/Dragster/Machine/Cpu.lean`), unchanged but for the name.
There it was compared with the SingleStepTests data, all documented opcodes.
-/

namespace Mach.Mos

inductive Mn where
  | ADC | AND | ASL | BCC | BCS | BEQ | BIT | BMI | BNE | BPL | BRK | BVC | BVS | CLC | CLD | CLI | CLV
  | CMP | CPX | CPY | DEC | DEX | DEY | EOR | INC | INX | INY | JMP | JSR | LDA | LDX | LDY | LSR | NOP
  | ORA | PHA | PHP | PLA | PLP | ROL | ROR | RTI | RTS | SBC | SEC | SED | SEI | STA | STX | STY | TAX
  | TAY | TSX | TXA | TXS | TYA
deriving DecidableEq, Repr

/-- Addressing modes. -/
inductive Md where
  | imp | acc | imm | zp | zpx | zpy | izx | izy | rel | abs | absx | absy | ind
deriving DecidableEq, Repr

/-- Instruction length in bytes. -/
def Md.len : Md → Nat
  | .imp | .acc => 1
  | .imm | .zp | .zpx | .zpy | .izx | .izy | .rel => 2
  | .abs | .absx | .absy | .ind => 3

open Mn Md in
/-- The opcode table, 16 rows of 16.  `none`: not a documented opcode. -/
def opcodeRow : Nat → List (Option (Mn × Md))
  | 0x0 => [some (BRK, imp), some (ORA, izx), none, none, none, some (ORA, zp), some (ASL, zp), none,
      some (PHP, imp), some (ORA, imm), some (ASL, acc), none, none, some (ORA, abs), some (ASL, abs), none]
  | 0x1 => [some (BPL, rel), some (ORA, izy), none, none, none, some (ORA, zpx), some (ASL, zpx), none,
      some (CLC, imp), some (ORA, absy), none, none, none, some (ORA, absx), some (ASL, absx), none]
  | 0x2 => [some (JSR, abs), some (AND, izx), none, none, some (BIT, zp), some (AND, zp), some (ROL, zp), none,
      some (PLP, imp), some (AND, imm), some (ROL, acc), none, some (BIT, abs), some (AND, abs), some (ROL, abs), none]
  | 0x3 => [some (BMI, rel), some (AND, izy), none, none, none, some (AND, zpx), some (ROL, zpx), none,
      some (SEC, imp), some (AND, absy), none, none, none, some (AND, absx), some (ROL, absx), none]
  | 0x4 => [some (RTI, imp), some (EOR, izx), none, none, none, some (EOR, zp), some (LSR, zp), none,
      some (PHA, imp), some (EOR, imm), some (LSR, acc), none, some (JMP, abs), some (EOR, abs), some (LSR, abs), none]
  | 0x5 => [some (BVC, rel), some (EOR, izy), none, none, none, some (EOR, zpx), some (LSR, zpx), none,
      some (CLI, imp), some (EOR, absy), none, none, none, some (EOR, absx), some (LSR, absx), none]
  | 0x6 => [some (RTS, imp), some (ADC, izx), none, none, none, some (ADC, zp), some (ROR, zp), none,
      some (PLA, imp), some (ADC, imm), some (ROR, acc), none, some (JMP, ind), some (ADC, abs), some (ROR, abs), none]
  | 0x7 => [some (BVS, rel), some (ADC, izy), none, none, none, some (ADC, zpx), some (ROR, zpx), none,
      some (SEI, imp), some (ADC, absy), none, none, none, some (ADC, absx), some (ROR, absx), none]
  | 0x8 => [none, some (STA, izx), none, none, some (STY, zp), some (STA, zp), some (STX, zp), none,
      some (DEY, imp), none, some (TXA, imp), none, some (STY, abs), some (STA, abs), some (STX, abs), none]
  | 0x9 => [some (BCC, rel), some (STA, izy), none, none, some (STY, zpx), some (STA, zpx), some (STX, zpy), none,
      some (TYA, imp), some (STA, absy), some (TXS, imp), none, none, some (STA, absx), none, none]
  | 0xA => [some (LDY, imm), some (LDA, izx), some (LDX, imm), none, some (LDY, zp), some (LDA, zp), some (LDX, zp), none,
      some (TAY, imp), some (LDA, imm), some (TAX, imp), none, some (LDY, abs), some (LDA, abs), some (LDX, abs), none]
  | 0xB => [some (BCS, rel), some (LDA, izy), none, none, some (LDY, zpx), some (LDA, zpx), some (LDX, zpy), none,
      some (CLV, imp), some (LDA, absy), some (TSX, imp), none, some (LDY, absx), some (LDA, absx), some (LDX, absy), none]
  | 0xC => [some (CPY, imm), some (CMP, izx), none, none, some (CPY, zp), some (CMP, zp), some (DEC, zp), none,
      some (INY, imp), some (CMP, imm), some (DEX, imp), none, some (CPY, abs), some (CMP, abs), some (DEC, abs), none]
  | 0xD => [some (BNE, rel), some (CMP, izy), none, none, none, some (CMP, zpx), some (DEC, zpx), none,
      some (CLD, imp), some (CMP, absy), none, none, none, some (CMP, absx), some (DEC, absx), none]
  | 0xE => [some (CPX, imm), some (SBC, izx), none, none, some (CPX, zp), some (SBC, zp), some (INC, zp), none,
      some (INX, imp), some (SBC, imm), some (NOP, imp), none, some (CPX, abs), some (SBC, abs), some (INC, abs), none]
  | 0xF => [some (BEQ, rel), some (SBC, izy), none, none, none, some (SBC, zpx), some (INC, zpx), none,
      some (SED, imp), some (SBC, absy), none, none, none, some (SBC, absx), some (INC, absx), none]
  | _ => []

def nth {α : Type} : List (Option α) → Nat → Option α
  | [], _ => none
  | a :: _, 0 => a
  | _ :: l, n + 1 => nth l n

def decode (op : Nat) : Option (Mn × Md) := nth (opcodeRow (op / 16)) (op % 16)

/-- Registers and flags. -/
structure Cpu where
  a : Nat
  x : Nat
  y : Nat
  sp : Nat
  pc : Nat
  c : Bool
  z : Bool
  i : Bool
  d : Bool
  v : Bool
  n : Bool
deriving DecidableEq, Repr

class Bus (M : Type) where
  rd : M → Nat → Nat
  wr : M → Nat → Nat → M

export Bus (rd wr)

/-! ### Arithmetic on bytes; `c` is 0 or 1 -/

def bit7 (v : Nat) : Bool := Nat.beq (v / 128 % 2) 1
def bit6 (v : Nat) : Bool := Nat.beq (v / 64 % 2) 1
def isZero (v : Nat) : Bool := Nat.beq v 0

def addVal (a b c : Nat) : Nat := (a + b + c) % 256
def addCarry (a b c : Nat) : Bool := Nat.ble 256 (a + b + c)
def addOver (a b c : Nat) : Bool := bit7 ((a ^^^ addVal a b c) &&& (b ^^^ addVal a b c))

/-- Decimal addition, before the correction of the high digit. -/
def dadd (a b c : Nat) : Nat :=
  let l := a % 16 + b % 16 + c
  a / 16 * 16 + b / 16 * 16 + bif Nat.ble 10 l then (l + 6) % 16 + 16 else l
def daddVal (a b c : Nat) : Nat :=
  bif Nat.ble 160 (dadd a b c) then (dadd a b c + 96) % 256 else dadd a b c
def daddCarry (a b c : Nat) : Bool := Nat.ble 160 (dadd a b c)
def daddOver (a b c : Nat) : Bool := bit7 ((a ^^^ dadd a b c) &&& (b ^^^ dadd a b c))

/-- `a - b - (1 - c)` in binary. -/
def subVal (a b c : Nat) : Nat := addVal a (255 - b) c
def subCarry (a b c : Nat) : Bool := addCarry a (255 - b) c
def subOver (a b c : Nat) : Bool := addOver a (255 - b) c

/-- Decimal subtraction (value only; the flags are the binary ones). -/
def dsubVal (a b c : Nat) : Nat :=
  let l := a % 16 + 15 + c - b % 16
  let h := bif Nat.blt l 16 then a / 16 * 16 + 256 - b / 16 * 16 + (l + 10) % 16 - 16
    else a / 16 * 16 + 256 - b / 16 * 16 + l - 16
  bif Nat.blt h 256 then (h + 160) % 256 else h % 256

def shl (v c : Nat) : Nat := (2 * v + c) % 256
def shr (v c : Nat) : Nat := v / 2 + 128 * c
def bit0 (v : Nat) : Bool := Nat.beq (v % 2) 1
def inc (v : Nat) : Nat := (v + 1) % 256
def dec (v : Nat) : Nat := (v + 255) % 256
def cmpCarry (a b : Nat) : Bool := Nat.ble b a
def cmpDiff (a b : Nat) : Nat := (a + 256 - b) % 256

/-- The status byte as pushed by `PHP` and `BRK`. -/
def Cpu.status (s : Cpu) : Nat :=
  s.c.toNat + 2 * s.z.toNat + 4 * s.i.toNat + 8 * s.d.toNat + 48 + 64 * s.v.toNat + 128 * s.n.toNat

def Cpu.setStatus (s : Cpu) (p : Nat) : Cpu :=
  { s with
    c := bit0 p, z := bit0 (p / 2), i := bit0 (p / 4), d := bit0 (p / 8), v := bit6 p, n := bit7 p }

def Cpu.nz (s : Cpu) (v : Nat) : Cpu := { s with z := isZero v, n := bit7 v }

variable {M : Type} [Bus M]

/-- Read two bytes as an address, low byte first. -/
def rd2 (m : M) (lo hi : Nat) : Nat := rd m lo + 256 * rd m hi

/-- Address of the operand. -/
def operandAddr (s : Cpu) (m : M) : Md → Nat
  | .imp | .acc => 0
  | .imm => (s.pc + 1) % 65536
  | .zp => rd m ((s.pc + 1) % 65536)
  | .zpx => (rd m ((s.pc + 1) % 65536) + s.x) % 256
  | .zpy => (rd m ((s.pc + 1) % 65536) + s.y) % 256
  | .izx =>
    let p := (rd m ((s.pc + 1) % 65536) + s.x) % 256
    rd2 m p ((p + 1) % 256)
  | .izy =>
    let p := rd m ((s.pc + 1) % 65536)
    (rd2 m p ((p + 1) % 256) + s.y) % 65536
  | .rel =>
    let o := rd m ((s.pc + 1) % 65536)
    (s.pc + 2 + o + bif Nat.ble 128 o then 65280 else 0) % 65536
  | .abs => rd2 m ((s.pc + 1) % 65536) ((s.pc + 2) % 65536)
  | .absx => (rd2 m ((s.pc + 1) % 65536) ((s.pc + 2) % 65536) + s.x) % 65536
  | .absy => (rd2 m ((s.pc + 1) % 65536) ((s.pc + 2) % 65536) + s.y) % 65536
  | .ind =>
    let p := rd2 m ((s.pc + 1) % 65536) ((s.pc + 2) % 65536)
    rd2 m p (p / 256 * 256 + (p + 1) % 256)

/-- Stack address. -/
def stk (sp : Nat) : Nat := 256 + sp

/-- Instructions that load a value: what they do to the registers. -/
def execRead (s : Cpu) (b : Nat) : Mn → Option Cpu
  | .LDA => some { s.nz b with a := b }
  | .LDX => some { s.nz b with x := b }
  | .LDY => some { s.nz b with y := b }
  | .AND => some { s.nz (s.a &&& b) with a := s.a &&& b }
  | .ORA => some { s.nz (s.a ||| b) with a := s.a ||| b }
  | .EOR => some { s.nz (s.a ^^^ b) with a := s.a ^^^ b }
  | .ADC => some <|
    bif s.d then
      { s with
        a := daddVal s.a b s.c.toNat, c := daddCarry s.a b s.c.toNat, v := daddOver s.a b s.c.toNat
        z := isZero (addVal s.a b s.c.toNat), n := bit7 (dadd s.a b s.c.toNat) }
    else
      { s.nz (addVal s.a b s.c.toNat) with
        a := addVal s.a b s.c.toNat, c := addCarry s.a b s.c.toNat, v := addOver s.a b s.c.toNat }
  | .SBC => some
    { s.nz (subVal s.a b s.c.toNat) with
      a := bif s.d then dsubVal s.a b s.c.toNat else subVal s.a b s.c.toNat
      c := subCarry s.a b s.c.toNat, v := subOver s.a b s.c.toNat }
  | .CMP => some { s.nz (cmpDiff s.a b) with c := cmpCarry s.a b }
  | .CPX => some { s.nz (cmpDiff s.x b) with c := cmpCarry s.x b }
  | .CPY => some { s.nz (cmpDiff s.y b) with c := cmpCarry s.y b }
  | .BIT => some { s with z := isZero (s.a &&& b), n := bit7 b, v := bit6 b }
  | _ => none

/-- Stores: which register is written. -/
def execStore (s : Cpu) : Mn → Option Nat
  | .STA => some s.a
  | .STX => some s.x
  | .STY => some s.y
  | _ => none

/-- Read-modify-write instructions: the new value and the new carry. -/
def execRmw (c : Bool) (b : Nat) : Mn → Option (Nat × Bool)
  | .ASL => some (shl b 0, bit7 b)
  | .ROL => some (shl b c.toNat, bit7 b)
  | .LSR => some (shr b 0, bit0 b)
  | .ROR => some (shr b c.toNat, bit0 b)
  | .INC => some (inc b, c)
  | .DEC => some (dec b, c)
  | _ => none

/-- Instructions that touch only registers. -/
def execImplied (s : Cpu) : Mn → Option Cpu
  | .NOP => some s
  | .TAX => some { s.nz s.a with x := s.a }
  | .TAY => some { s.nz s.a with y := s.a }
  | .TXA => some { s.nz s.x with a := s.x }
  | .TYA => some { s.nz s.y with a := s.y }
  | .TSX => some { s.nz s.sp with x := s.sp }
  | .TXS => some { s with sp := s.x }
  | .INX => some { s.nz (inc s.x) with x := inc s.x }
  | .INY => some { s.nz (inc s.y) with y := inc s.y }
  | .DEX => some { s.nz (dec s.x) with x := dec s.x }
  | .DEY => some { s.nz (dec s.y) with y := dec s.y }
  | .CLC => some { s with c := false }
  | .SEC => some { s with c := true }
  | .CLD => some { s with d := false }
  | .SED => some { s with d := true }
  | .CLI => some { s with i := false }
  | .SEI => some { s with i := true }
  | .CLV => some { s with v := false }
  | _ => none

/-- Branches: which flag, and the value for which the branch is taken. -/
def branchTaken (s : Cpu) : Mn → Option Bool
  | .BCC => some (!s.c)
  | .BCS => some s.c
  | .BNE => some (!s.z)
  | .BEQ => some s.z
  | .BPL => some (!s.n)
  | .BMI => some s.n
  | .BVC => some (!s.v)
  | .BVS => some s.v
  | _ => none

/-- Jumps, subroutines and the stack.  `ea` is the operand address. -/
def execOther (s : Cpu) (m : M) (ea : Nat) : Mn → Option (Cpu × M)
  | .JMP => some ({ s with pc := ea }, m)
  | .JSR =>
    let r := (s.pc + 2) % 65536
    let lo := rd m ((s.pc + 1) % 65536)
    let m := wr m (stk s.sp) (r / 256)
    let m := wr m (stk (dec s.sp)) (r % 256)
    some ({ s with pc := lo + 256 * rd m r, sp := dec (dec s.sp) }, m)
  | .RTS => some ({ s with
      pc := (rd2 m (stk (inc s.sp)) (stk (inc (inc s.sp))) + 1) % 65536, sp := inc (inc s.sp) }, m)
  | .RTI =>
    let t := s.setStatus (rd m (stk (inc s.sp)))
    some ({ t with
      pc := rd2 m (stk (inc (inc s.sp))) (stk (inc (inc (inc s.sp)))), sp := inc (inc (inc s.sp)) }, m)
  | .BRK =>
    let r := (s.pc + 2) % 65536
    let m := wr m (stk s.sp) (r / 256)
    let m := wr m (stk (dec s.sp)) (r % 256)
    let m := wr m (stk (dec (dec s.sp))) s.status
    some ({ s with pc := rd2 m 0xFFFE 0xFFFF, sp := dec (dec (dec s.sp)), i := true }, m)
  | .PHA => some ({ s with pc := (s.pc + 1) % 65536, sp := dec s.sp }, wr m (stk s.sp) s.a)
  | .PHP => some ({ s with pc := (s.pc + 1) % 65536, sp := dec s.sp }, wr m (stk s.sp) s.status)
  | .PLA =>
    let b := rd m (stk (inc s.sp))
    some ({ s.nz b with pc := (s.pc + 1) % 65536, sp := inc s.sp, a := b }, m)
  | .PLP =>
    let t := s.setStatus (rd m (stk (inc s.sp)))
    some ({ t with pc := (s.pc + 1) % 65536, sp := inc s.sp }, m)
  | _ => none

/-- Kinds of instruction. -/
inductive Kind where
  | read | store | rmw | implied | branch | other
deriving DecidableEq, Repr

def Mn.kind : Mn → Kind
  | .LDA | .LDX | .LDY | .AND | .ORA | .EOR | .ADC | .SBC | .CMP | .CPX | .CPY | .BIT => .read
  | .STA | .STX | .STY => .store
  | .ASL | .ROL | .LSR | .ROR | .INC | .DEC => .rmw
  | .BCC | .BCS | .BNE | .BEQ | .BPL | .BMI | .BVC | .BVS => .branch
  | .JMP | .JSR | .RTS | .RTI | .BRK | .PHA | .PHP | .PLA | .PLP => .other
  | _ => .implied

/-- Execute one decoded instruction. -/
def exec (s : Cpu) (m : M) (mn : Mn) (md : Md) : Option (Cpu × M) :=
  let next := (s.pc + md.len) % 65536
  let ea := operandAddr s m md
  match mn.kind with
  | .read => (execRead s (rd m ea) mn).map fun t => ({ t with pc := next }, m)
  | .store => (execStore s mn).map fun b => ({ s with pc := next }, wr m ea b)
  | .rmw =>
    match md with
    | .acc => (execRmw s.c s.a mn).map fun r => ({ s.nz r.1 with a := r.1, c := r.2, pc := next }, m)
    | _ => (execRmw s.c (rd m ea) mn).map fun r => ({ s.nz r.1 with c := r.2, pc := next }, wr m ea r.1)
  | .implied => (execImplied s mn).map fun t => ({ t with pc := next }, m)
  | .branch => (branchTaken s mn).map fun t => ({ s with pc := bif t then ea else next }, m)
  | .other => execOther s m ea mn

/-- Execute the instruction at the program counter.  `none`: not a documented opcode. -/
def step (s : Cpu) (m : M) : Option (Cpu × M) :=
  match decode (rd m s.pc) with
  | none => none
  | some (mn, md) => exec s m mn md

end Mach.Mos
