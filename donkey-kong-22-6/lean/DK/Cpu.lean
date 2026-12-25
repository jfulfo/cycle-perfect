/-!
# A model of the Z80, one whole instruction at a time

Bytes, flags (0 or 1) and addresses are natural numbers.  Cycle counts, the refresh register, interrupts
enabled by `EI` and the shadow registers are not modelled; opcodes that need them, and some the game does not use in play,
decode to `none`.  The two undocumented flag bits (3 and 5 of F) are taken from outside (`Bus.xy`), so the
model allows every value the real chip could give them.

An instruction is decoded to `Ins` and then written as a short list of micro-operations (`micro`) on byte registers.
The micro-operations are run here on numbers and in `DK/Abs.lean` on symbolic values, so there is one definition of what an
instruction does.  `SstMain.lean` compares this file with SingleStepTests/z80.
The overall layout follows the 6502 proof in the Dragster proof in this repository (same computer, another project).
-/
set_option linter.constructorNameAsVariable false
namespace DK

class Bus (μ : Type) where
  rd : μ → Nat → Nat
  wr : μ → Nat → Nat → μ
  /-- next value of the undocumented flag bits -/
  xy : μ → Nat
export Bus (rd wr)

/-- Byte registers, flags (`sf` .. `cy`), the undocumented flag bits `xf`, and two temporaries used inside one instruction. -/
inductive R | a | b | c | d | e | h | l | xh | xl | yh | yl | sf | zf | hf | pf | nf | cy | xf | t | u
deriving DecidableEq, Repr
abbrev Reg := R
/-- register pairs -/
inductive RP | BC | DE | HL | IX | IY | SP
deriving DecidableEq, Repr
/-- memory operands -/
inductive MM | hl | bc | de | ix (d : Nat) | iy (d : Nat) | at (nn : Nat)
deriving DecidableEq, Repr
inductive Loc | r (r : Reg) | n (v : Nat) | m (m : MM)
deriving DecidableEq, Repr
inductive Alu | add | adc | sub | sbc | and | xor | or | cp
deriving DecidableEq, Repr
inductive Rot | rlc | rrc | rl | rr | sla | sra | srl
deriving DecidableEq, Repr
inductive CC | nz | z | nc | c | po | pe | p | m
deriving DecidableEq, Repr

inductive Ins
  | nop
  | ld (dst src : Loc)
  | alu (op : Alu) (src : Loc)
  | inc (l : Loc) | dec (l : Loc)
  | rotA (op : Rot)
  | rot (op : Rot) (l : Loc)
  | bit (b : Nat) (l : Loc) | res (b : Nat) (l : Loc) | set (b : Nat) (l : Loc)
  | cpl | scf | ccf | neg | daa
  | ldi16 (rp : RP) (nn : Nat) | ldm16 (rp : RP) (nn : Nat) | stm16 (nn : Nat) (rp : RP)
  | add16 (dst src : RP) | adc16 (src : RP) | sbc16 (src : RP)
  | inc16 (rp : RP) | dec16 (rp : RP)
  | push (rp : RP) | pop (rp : RP) | pushAF | popAF
  | exDEHL | ldSP (rp : RP)
  | jp (nn : Nat) | jpc (c : CC) (nn : Nat) | djnz (nn : Nat) | jpr (rp : RP)
  | call (nn : Nat) | callc (c : CC) (nn : Nat) | ret | retc (c : CC)
  | ldir | cpir
deriving DecidableEq, Repr

/-- One value for each register. -/
structure File (α : Type) where
  a : α
  b : α
  c : α
  d : α
  e : α
  h : α
  l : α
  xh : α
  xl : α
  yh : α
  yl : α
  sf : α
  zf : α
  hf : α
  pf : α
  nf : α
  cy : α
  xf : α
  t : α
  u : α
deriving DecidableEq, Repr, Inhabited

def File.get {α} (f : File α) : R → α
  | .a => f.a
  | .b => f.b
  | .c => f.c
  | .d => f.d
  | .e => f.e
  | .h => f.h
  | .l => f.l
  | .xh => f.xh
  | .xl => f.xl
  | .yh => f.yh
  | .yl => f.yl
  | .sf => f.sf
  | .zf => f.zf
  | .hf => f.hf
  | .pf => f.pf
  | .nf => f.nf
  | .cy => f.cy
  | .xf => f.xf
  | .t => f.t
  | .u => f.u
def File.put {α} (f : File α) (v : α) : R → File α
  | .a => { f with a := v }
  | .b => { f with b := v }
  | .c => { f with c := v }
  | .d => { f with d := v }
  | .e => { f with e := v }
  | .h => { f with h := v }
  | .l => { f with l := v }
  | .xh => { f with xh := v }
  | .xl => { f with xl := v }
  | .yh => { f with yh := v }
  | .yl => { f with yl := v }
  | .sf => { f with sf := v }
  | .zf => { f with zf := v }
  | .hf => { f with hf := v }
  | .pf => { f with pf := v }
  | .nf => { f with nf := v }
  | .cy => { f with cy := v }
  | .xf => { f with xf := v }
  | .t => { f with t := v }
  | .u => { f with u := v }

/-! ### Arithmetic on bytes -/
def w16 (n : Nat) : Nat := n % 65536
def add8 (a b c : Nat) : Nat := (a + b + c) % 256
def addC (a b c : Nat) : Nat := bif Nat.ble 256 (a + b + c) then 1 else 0
def sub8 (a b c : Nat) : Nat := (a + 512 - (b + c)) % 256
def subC (a b c : Nat) : Nat := bif Nat.ble (b + c) a then 0 else 1
def isz (a : Nat) : Nat := bif Nat.beq a 0 then 1 else 0
def bitn (a n : Nat) : Nat := a >>> n % 2
def sgn (a : Nat) : Nat := bif Nat.ble 128 a then 1 else 0
def parity (a : Nat) : Nat :=
  1 - (bitn a 0 + bitn a 1 + bitn a 2 + bitn a 3 + bitn a 4 + bitn a 5 + bitn a 6 + bitn a 7) % 2
def addH (a b c : Nat) : Nat := (a % 16 + b % 16 + c) / 16
def subH (a b c : Nat) : Nat := bif Nat.ble (b % 16 + c) (a % 16) then 0 else 1
def addV (a b c : Nat) : Nat := sgn ((a ^^^ add8 a b c) &&& (b ^^^ add8 a b c))
def subV (a b c : Nat) : Nat := sgn ((a ^^^ b) &&& (a ^^^ sub8 a b c))
def shl8 (a c : Nat) : Nat := (2 * a + c) % 256
def shr8 (a c : Nat) : Nat := a / 2 + 128 * c
/-- sign-extended displacement -/
def disp (d : Nat) : Nat := bif Nat.ble 128 d then d + 65280 else d

/-! ### Decoding -/
/-- Index mode of the prefix: 0 none, 1 `DD`, 2 `FD`. -/
def r8 (ix : Nat) (d : Nat) : Nat → Loc
  | 0 => .r .b | 1 => .r .c | 2 => .r .d | 3 => .r .e
  | 4 => .r (match ix with | 0 => .h | 1 => .xh | _ => .yh)
  | 5 => .r (match ix with | 0 => .l | 1 => .xl | _ => .yl)
  | 6 => .m (match ix with | 0 => .hl | 1 => .ix d | _ => .iy d)
  | _ => .r .a
def rpOf (ix : Nat) : Nat → RP
  | 0 => .BC | 1 => .DE | 2 => (match ix with | 0 => .HL | 1 => .IX | _ => .IY) | _ => .SP
def aluOf : Nat → Alu
  | 0 => .add | 1 => .adc | 2 => .sub | 3 => .sbc | 4 => .and | 5 => .xor | 6 => .or | _ => .cp
def ccOf : Nat → CC
  | 0 => .nz | 1 => .z | 2 => .nc | 3 => .c | 4 => .po | 5 => .pe | 6 => .p | _ => .m
def rotOf : Nat → Option Rot
  | 0 => some .rlc | 1 => some .rrc | 2 => some .rl | 3 => some .rr | 4 => some .sla | 5 => some .sra
  | 7 => some .srl | _ => none

def isM : Loc → Bool | .m _ => true | _ => false

/-- Instruction after the prefix: `op` the opcode, `p` the address of the byte after it, `f` reads program bytes.
Result: instruction and address of the next one. -/
def decMain (f : Nat → Nat) (ix op p : Nat) : Option (Ins × Nat) :=
  let y := op / 8 % 8
  let z := op % 8
  let q := y % 2
  let pp := y / 2
  let n := f p
  let nn := n + 256 * f (w16 (p + 1))
  let p1 := w16 (p + 1)
  let p2 := w16 (p + 2)
  match op / 64 with
  | 0 => match z with
    | 0 => match y with
      | 0 => some (.nop, p)
      | 1 => none
      | 2 => some (.djnz (w16 (p1 + disp n)), p1)
      | 3 => some (.jp (w16 (p1 + disp n)), p1)
      | y => some (.jpc (ccOf (y - 4)) (w16 (p1 + disp n)), p1)
    | 1 => bif Nat.beq q 0 then some (.ldi16 (rpOf ix pp) nn, p2) else some (.add16 (rpOf ix 2) (rpOf ix pp), p)
    | 2 => match y with
      | 0 => some (.ld (.m .bc) (.r .a), p)
      | 1 => some (.ld (.r .a) (.m .bc), p)
      | 2 => some (.ld (.m .de) (.r .a), p)
      | 3 => some (.ld (.r .a) (.m .de), p)
      | 4 => some (.stm16 nn (rpOf ix 2), p2)
      | 5 => some (.ldm16 (rpOf ix 2) nn, p2)
      | 6 => some (.ld (.m (.at nn)) (.r .a), p2)
      | _ => some (.ld (.r .a) (.m (.at nn)), p2)
    | 3 => bif Nat.beq q 0 then some (.inc16 (rpOf ix pp), p) else some (.dec16 (rpOf ix pp), p)
    | 4 => let l := r8 ix n y; some (.inc l, bif isM l && !Nat.beq ix 0 then p1 else p)
    | 5 => let l := r8 ix n y; some (.dec l, bif isM l && !Nat.beq ix 0 then p1 else p)
    | 6 => let l := r8 ix n y
      bif isM l && !Nat.beq ix 0 then some (.ld l (.n (f p1)), p2) else some (.ld l (.n n), p1)
    | _ => match y with
      | 0 => some (.rotA .rlc, p) | 1 => some (.rotA .rrc, p) | 2 => some (.rotA .rl, p) | 3 => some (.rotA .rr, p)
      | 4 => some (.daa, p) | 5 => some (.cpl, p) | 6 => some (.scf, p) | _ => some (.ccf, p)
  | 1 =>
    bif Nat.beq y 6 && Nat.beq z 6 then none
    else bif Nat.beq y 6 || Nat.beq z 6 then
      -- with a memory operand the other side is always a plain register
      some (.ld (bif Nat.beq y 6 then r8 ix n 6 else r8 0 0 y) (bif Nat.beq z 6 then r8 ix n 6 else r8 0 0 z),
        bif Nat.beq ix 0 then p else p1)
    else some (.ld (r8 ix 0 y) (r8 ix 0 z), p)
  | 2 => let l := r8 ix n z; some (.alu (aluOf y) l, bif isM l && !Nat.beq ix 0 then p1 else p)
  | _ => match z with
    | 0 => some (.retc (ccOf y), p)
    | 1 => bif Nat.beq q 0 then some (bif Nat.beq pp 3 then .popAF else .pop (rpOf ix pp), p) else match pp with
      | 0 => some (.ret, p)
      | 2 => some (.jpr (rpOf ix 2), p)
      | 3 => some (.ldSP (rpOf ix 2), p)
      | _ => none
    | 2 => some (.jpc (ccOf y) nn, p2)
    | 3 => match y with
      | 0 => some (.jp nn, p2)
      | 5 => bif Nat.beq ix 0 then some (.exDEHL, p) else none
      | _ => none
    | 4 => some (.callc (ccOf y) nn, p2)
    | 5 => bif Nat.beq q 0 then some (bif Nat.beq pp 3 then .pushAF else .push (rpOf ix pp), p)
      else bif Nat.beq pp 0 then some (.call nn, p2) else none
    | 6 => some (.alu (aluOf y) (.n n), p1)
    | _ => some (.call (8 * y), p)

def decCB (l : Loc) (op : Nat) : Option Ins :=
  let y := op / 8 % 8
  match op / 64 with
  | 0 => (rotOf y).map (.rot · l)
  | 1 => some (.bit y l)
  | 2 => some (.res y l)
  | _ => some (.set y l)

def decED (f : Nat → Nat) (op p : Nat) : Option (Ins × Nat) :=
  let nn := f p + 256 * f (w16 (p + 1))
  let rp := rpOf 0 (op / 16 % 4)
  match op with
  | 0x44 => some (.neg, p)
  | 0xB0 => some (.ldir, p)
  | 0xB1 => some (.cpir, p)
  | _ => bif Nat.beq (op / 64) 1 then match op % 16 with
      | 2 => some (.sbc16 rp, p) | 10 => some (.adc16 rp, p)
      | 3 => some (.stm16 nn rp, w16 (p + 2)) | 11 => some (.ldm16 rp nn, w16 (p + 2))
      | _ => none
    else none

/-- The instruction at `pc` and the address after it. -/
def decode (f : Nat → Nat) (pc : Nat) : Option (Ins × Nat) :=
  let op := f pc
  let p := w16 (pc + 1)
  let idx (ix : Nat) : Option (Ins × Nat) :=
    let op := f p
    let p := w16 (p + 1)
    match op with
    | 0xCB => match f (w16 (p + 1)) % 8 with
      | 6 => (decCB (r8 ix (f p) 6) (f (w16 (p + 1)))).map (·, w16 (p + 2))
      | _ => none
    | 0xDD | 0xED | 0xFD => none
    | _ => decMain f ix op p
  match op with
  | 0xCB => (decCB (r8 0 0 (f p % 8)) (f p)).map (·, w16 (p + 1))
  | 0xDD => idx 1
  | 0xFD => idx 2
  | 0xED => decED f (f p) (w16 (p + 1))
  | _ => decMain f 0 op p

/-! ### Micro-operations -/
inductive O1 | sgn | isz | par | bit (n : Nat) | shl (n : Nat) | flip
deriving DecidableEq, Repr
inductive O2 | and | or | xor | shl8 | shr8 | daaR | daaC
deriving DecidableEq, Repr
inductive O3 | add8 | addC | addH | addV | sub8 | subC | subH | subV | pack
deriving DecidableEq, Repr

/-- `pk = 4 n + 2 h + c` -/
def daaC (a pk : Nat) : Nat := bif Nat.beq (pk % 2) 1 then 1 else bif Nat.ble 0x9A a then 1 else 0
def daaR (a pk : Nat) : Nat :=
  let lo := bif Nat.beq (pk / 2 % 2) 1 then true else Nat.ble 10 (a % 16)
  let q := (bif lo then 6 else 0) + 0x60 * daaC a pk
  bif Nat.beq (pk / 4) 0 then add8 a q 0 else sub8 a q 0

def ev1 : O1 → Nat → Nat
  | .sgn, a => sgn a | .isz, a => isz a | .par, a => parity a | .bit n, a => bitn a n
  | .shl n, a => a <<< n | .flip, a => 1 - a
def ev2 : O2 → Nat → Nat → Nat
  | .and, a, b => a &&& b | .or, a, b => a ||| b | .xor, a, b => a ^^^ b
  | .shl8, a, b => shl8 a b | .shr8, a, b => shr8 a b | .daaR, a, b => daaR a b | .daaC, a, b => daaC a b
def ev3 : O3 → Nat → Nat → Nat → Nat
  | .add8, a, b, c => add8 a b c | .addC, a, b, c => addC a b c | .addH, a, b, c => addH a b c | .addV, a, b, c => addV a b c
  | .sub8, a, b, c => sub8 a b c | .subC, a, b, c => subC a b c | .subH, a, b, c => subH a b c | .subV, a, b, c => subV a b c
  | .pack, a, b, c => 4 * a + 2 * b + c

/-- expressions over the registers -/
inductive X | k (n : Nat) | r (q : R) | o1 (o : O1) (x : X) | o2 (o : O2) (x y : X) | o3 (o : O3) (x y z : X)
deriving Repr
inductive U
  | set (q : R) (x : X)
  /-- read / write the byte at address `256 h + l` -/
  | ld (q : R) (h l : X) | st (h l v : X)
  | push (x : X) | pop (q : R) | incsp | setsp (nn : Nat)
  /-- undocumented flag bits from outside -/
  | xy
  /-- continue with the rest of the list only if `x = 1` -/
  | when (x : X)
  | goto (nn : Nat) | jump (h l : X)
deriving Repr

def X.ev (f : File Nat) : X → Nat
  | .k n => n
  | .r q => f.get q
  | .o1 o x => ev1 o (x.ev f)
  | .o2 o x y => ev2 o (x.ev f) (y.ev f)
  | .o3 o x y z => ev3 o (x.ev f) (y.ev f) (z.ev f)

/-! ### Instructions as micro-operations -/
def RP.hl : RP → Option (R × R)
  | .BC => some (.b, .c) | .DE => some (.d, .e) | .HL => some (.h, .l)
  | .IX => some (.xh, .xl) | .IY => some (.yh, .yl) | .SP => none

def zr : X := .k 0
def idx (h l : R) (d : Nat) : X × X :=
  (.o3 .add8 (.r h) (.k (bif Nat.ble 128 d then 255 else 0)) (.o3 .addC (.r l) (.k d) zr), .o3 .add8 (.r l) (.k d) zr)
def MM.addr : MM → X × X
  | .hl => (.r .h, .r .l) | .bc => (.r .b, .r .c) | .de => (.r .d, .r .e)
  | .ix d => idx .xh .xl d | .iy d => idx .yh .yl d
  | .at nn => (.k (nn / 256), .k (nn % 256))

/-- bring an operand into `q` -/
def Loc.fetch (q : R) : Loc → List U
  | .r s => [.set q (.r s)]
  | .n v => [.set q (.k v)]
  | .m a => [.ld q a.addr.1 a.addr.2]
def Loc.store (x : X) : Loc → List U
  | .r s => [.set s x]
  | .n _ => []
  | .m a => [.st a.addr.1 a.addr.2 x]

def szp (r : X) : List U := [.set .sf (.o1 .sgn r), .set .zf (.o1 .isz r)]

/-- `u := a op t` with all flags; the carry is set last because the others use the old one -/
def uAlu (op : Alu) : List U :=
  let arith (r c h v : O3) (n : Nat) (ci : X) : List U :=
    [.set .u (.o3 r (.r .a) (.r .t) ci)] ++ szp (.r .u) ++
    [.set .hf (.o3 h (.r .a) (.r .t) ci), .set .pf (.o3 v (.r .a) (.r .t) ci), .set .nf (.k n), .xy,
     .set .cy (.o3 c (.r .a) (.r .t) ci)]
  let logic (o : O2) (h : Nat) : List U :=
    [.set .u (.o2 o (.r .a) (.r .t))] ++ szp (.r .u) ++
    [.set .hf (.k h), .set .pf (.o1 .par (.r .u)), .set .nf zr, .xy, .set .cy zr]
  let wb : List U := [.set .a (.r .u)]
  match op with
  | .add => arith .add8 .addC .addH .addV 0 zr ++ wb
  | .adc => arith .add8 .addC .addH .addV 0 (.r .cy) ++ wb
  | .sub => arith .sub8 .subC .subH .subV 1 zr ++ wb
  | .sbc => arith .sub8 .subC .subH .subV 1 (.r .cy) ++ wb
  | .cp => arith .sub8 .subC .subH .subV 1 zr
  | .and => logic .and 1 ++ wb
  | .xor => logic .xor 0 ++ wb
  | .or => logic .or 0 ++ wb

/-- rotation of `q`: result and carry -/
def uRot (op : Rot) (q : R) : X × X :=
  let top : X := .o1 .sgn (.r q)
  let low : X := .o1 (.bit 0) (.r q)
  match op with
  | .rlc => (.o2 .shl8 (.r q) top, top) | .rrc => (.o2 .shr8 (.r q) low, low)
  | .rl => (.o2 .shl8 (.r q) (.r .cy), top) | .rr => (.o2 .shr8 (.r q) (.r .cy), low)
  | .sla => (.o2 .shl8 (.r q) zr, top) | .sra => (.o2 .shr8 (.r q) top, low) | .srl => (.o2 .shr8 (.r q) zr, low)

/-- 1 if the condition holds -/
def CC.x : CC → X
  | .nz => .o1 .flip (.r .zf) | .z => .r .zf | .nc => .o1 .flip (.r .cy) | .c => .r .cy
  | .po => .o1 .flip (.r .pf) | .pe => .r .pf | .p => .o1 .flip (.r .sf) | .m => .r .sf

def uInc (h l : R) : List U :=
  [.set .u (.o3 .addC (.r l) (.k 1) zr), .set l (.o3 .add8 (.r l) (.k 1) zr), .set h (.o3 .add8 (.r h) zr (.r .u))]
def uDec (h l : R) : List U :=
  [.set .u (.o3 .subC (.r l) (.k 1) zr), .set l (.o3 .sub8 (.r l) (.k 1) zr), .set h (.o3 .sub8 (.r h) zr (.r .u))]
/-- 1 if BC is not 0 -/
def bcnz : X := .o1 .flip (.o1 .isz (.o2 .or (.r .b) (.r .c)))
/-- the byte F; the register `xf` holds its two undocumented bits in place, and nothing else is let through -/
def xF : X :=
  let o (q : R) (n : Nat) (x : X) : X := .o2 .or (.o1 (.shl n) (.r q)) x
  o .sf 7 (o .zf 6 (o .hf 4 (o .pf 2 (o .nf 1 (.o2 .or (.r .cy) (.o2 .and (.r .xf) (.k 0x28)))))))
def uCall (nx nn : Nat) : List U := [.push (.k (nx / 256)), .push (.k (nx % 256)), .goto nn]
def uRet : List U := [.pop .t, .pop .u, .jump (.r .u) (.r .t)]

/-- The instruction at address `here`, whose successor in memory is at `nx`; the program counter is already `nx`. -/
def micro (here nx : Nat) : Ins → Option (List U)
  | .nop => some []
  | .ld d s => some (s.fetch .t ++ d.store (.r .t))
  -- `XOR A`, `SUB A`, `AND A`, `OR A` do not depend on, or do not change, A; written so that this is visible
  | .alu .xor (.r .a) => some ([.set .a zr, .set .t zr] ++ uAlu .xor)
  | .alu .sub (.r .a) => some ([.set .a zr, .set .t zr] ++ uAlu .sub)
  | .alu .and (.r .a) => some ([.set .u (.r .a)] ++ szp (.r .u) ++
      [.set .hf (.k 1), .set .pf (.o1 .par (.r .u)), .set .nf zr, .xy, .set .cy zr])
  | .alu .or (.r .a) => some ([.set .u (.r .a)] ++ szp (.r .u) ++
      [.set .hf zr, .set .pf (.o1 .par (.r .u)), .set .nf zr, .xy, .set .cy zr])
  | .alu op l => some (l.fetch .t ++ uAlu op)
  | .inc l => some (l.fetch .t ++ [.set .u (.o3 .add8 (.r .t) (.k 1) zr)] ++ szp (.r .u) ++
      [.set .hf (.o3 .addH (.r .t) (.k 1) zr), .set .pf (.o3 .addV (.r .t) (.k 1) zr), .set .nf zr, .xy] ++ l.store (.r .u))
  | .dec l => some (l.fetch .t ++ [.set .u (.o3 .sub8 (.r .t) (.k 1) zr)] ++ szp (.r .u) ++
      [.set .hf (.o3 .subH (.r .t) (.k 1) zr), .set .pf (.o3 .subV (.r .t) (.k 1) zr), .set .nf (.k 1), .xy] ++ l.store (.r .u))
  | .rotA op => some [.set .u (uRot op .a).1, .set .cy (uRot op .a).2, .set .a (.r .u), .set .hf zr, .set .nf zr, .xy]
  | .rot op l => some (l.fetch .t ++ [.set .u (uRot op .t).1, .set .cy (uRot op .t).2] ++ szp (.r .u) ++
      [.set .hf zr, .set .pf (.o1 .par (.r .u)), .set .nf zr, .xy] ++ l.store (.r .u))
  | .bit b l => some (l.fetch .t ++ [.set .t (.o1 (.bit b) (.r .t)), .set .sf (bif Nat.beq b 7 then .r .t else zr),
      .set .zf (.o1 .flip (.r .t)), .set .pf (.r .zf), .set .hf (.k 1), .set .nf zr, .xy])
  | .res b l => some (l.fetch .t ++ l.store (.o2 .and (.r .t) (.k (255 - 1 <<< b))))
  | .set b l => some (l.fetch .t ++ l.store (.o2 .or (.r .t) (.k (1 <<< b))))
  | .cpl => some [.set .a (.o2 .xor (.r .a) (.k 255)), .set .hf (.k 1), .set .nf (.k 1), .xy]
  | .scf => some [.set .cy (.k 1), .set .hf zr, .set .nf zr, .xy]
  | .ccf => some [.set .hf (.r .cy), .set .cy (.o1 .flip (.r .cy)), .set .nf zr, .xy]
  | .neg => some ([.set .t (.r .a), .set .a zr] ++ uAlu .sub)
  | .daa => some ([.set .t (.o3 .pack (.r .nf) (.r .hf) (.r .cy)), .set .u (.o2 .daaR (.r .a) (.r .t)),
      .set .cy (.o2 .daaC (.r .a) (.r .t)), .set .hf (.o1 (.bit 4) (.o2 .xor (.r .a) (.r .u))),
      .set .pf (.o1 .par (.r .u))] ++ szp (.r .u) ++ [.xy, .set .a (.r .u)])
  | .ldi16 rp nn => match rp.hl with
    | some (h, l) => some [.set h (.k (nn / 256)), .set l (.k (nn % 256))]
    | none => some [.setsp nn]
  | .ldm16 rp nn => rp.hl.map fun (h, l) =>
      [.ld l (.k (nn / 256)) (.k (nn % 256)), .ld h (.k (w16 (nn + 1) / 256)) (.k (w16 (nn + 1) % 256))]
  | .stm16 nn rp => rp.hl.map fun (h, l) =>
      [.st (.k (nn / 256)) (.k (nn % 256)) (.r l), .st (.k (w16 (nn + 1) / 256)) (.k (w16 (nn + 1) % 256)) (.r h)]
  | .add16 d s => match d.hl, s.hl with
    | some (h, l), some (h', l') => some [.set .t (.o3 .addC (.r l) (.r l') zr), .set .u (.r h'), .set l (.o3 .add8 (.r l) (.r l') zr),
        .set .hf (.o3 .addH (.r h) (.r .u) (.r .t)), .set .cy (.o3 .addC (.r h) (.r .u) (.r .t)),
        .set h (.o3 .add8 (.r h) (.r .u) (.r .t)), .set .nf zr, .xy]
    | _, _ => none
  | .adc16 s => s.hl.map fun (h', l') =>
      [.set .t (.o3 .addC (.r .l) (.r l') (.r .cy)), .set .l (.o3 .add8 (.r .l) (.r l') (.r .cy)),
       .set .hf (.o3 .addH (.r .h) (.r h') (.r .t)), .set .pf (.o3 .addV (.r .h) (.r h') (.r .t)),
       .set .cy (.o3 .addC (.r .h) (.r h') (.r .t)), .set .h (.o3 .add8 (.r .h) (.r h') (.r .t)),
       .set .sf (.o1 .sgn (.r .h)), .set .zf (.o1 .isz (.o2 .or (.r .h) (.r .l))), .set .nf zr, .xy]
  | .sbc16 s => s.hl.map fun (h', l') =>
      [.set .t (.o3 .subC (.r .l) (.r l') (.r .cy)), .set .l (.o3 .sub8 (.r .l) (.r l') (.r .cy)),
       .set .hf (.o3 .subH (.r .h) (.r h') (.r .t)), .set .pf (.o3 .subV (.r .h) (.r h') (.r .t)),
       .set .cy (.o3 .subC (.r .h) (.r h') (.r .t)), .set .h (.o3 .sub8 (.r .h) (.r h') (.r .t)),
       .set .sf (.o1 .sgn (.r .h)), .set .zf (.o1 .isz (.o2 .or (.r .h) (.r .l))), .set .nf (.k 1), .xy]
  | .inc16 rp => match rp.hl with | some (h, l) => some (uInc h l) | none => some [.incsp]
  | .dec16 rp => rp.hl.map fun (h, l) => uDec h l
  | .push rp => rp.hl.map fun (h, l) => [.push (.r h), .push (.r l)]
  | .pop rp => rp.hl.map fun (h, l) => [.pop l, .pop h]
  | .pushAF => some [.push (.r .a), .push xF]
  | .popAF => some [.pop .t, .set .sf (.o1 (.bit 7) (.r .t)), .set .zf (.o1 (.bit 6) (.r .t)), .set .hf (.o1 (.bit 4) (.r .t)),
      .set .pf (.o1 (.bit 2) (.r .t)), .set .nf (.o1 (.bit 1) (.r .t)), .set .cy (.o1 (.bit 0) (.r .t)),
      .set .xf (.o2 .and (.r .t) (.k 0x28)), .pop .a]
  | .exDEHL => some [.set .t (.r .d), .set .u (.r .e), .set .d (.r .h), .set .e (.r .l), .set .h (.r .t), .set .l (.r .u)]
  | .ldSP _ => none
  | .jp nn => some [.goto nn]
  | .jpc c nn => some [.when c.x, .goto nn]
  | .djnz nn => some [.set .b (.o3 .sub8 (.r .b) (.k 1) zr), .when (.o1 .flip (.o1 .isz (.r .b))), .goto nn]
  | .jpr rp => rp.hl.map fun (h, l) => [.jump (.r h) (.r l)]
  | .call nn => some (uCall nx nn)
  | .callc c nn => some (.when c.x :: uCall nx nn)
  | .ret => some uRet
  | .retc c => some (.when c.x :: uRet)
  | .ldir => some ([.ld .t (.r .h) (.r .l), .st (.r .d) (.r .e) (.r .t)] ++ uInc .h .l ++ uInc .d .e ++ uDec .b .c ++
      [.set .hf zr, .set .nf zr, .set .pf bcnz, .xy, .when (.r .pf), .goto here])
  | .cpir => some ([.ld .t (.r .h) (.r .l)] ++ [.set .u (.o3 .sub8 (.r .a) (.r .t) zr)] ++ szp (.r .u) ++
      [.set .hf (.o3 .subH (.r .a) (.r .t) zr), .set .nf (.k 1), .xy] ++ uInc .h .l ++ uDec .b .c ++
      [.set .pf bcnz, .when (.r .pf), .when (.o1 .flip (.r .zf)), .goto here])

/-! ### Running them on numbers -/
structure St (μ : Type) where
  f : File Nat
  sp : Nat
  pc : Nat
  m : μ

section
variable {μ : Type} [Bus μ]
def runU : List U → St μ → St μ
  | [], s => s
  | .set q x :: l, s => runU l { s with f := s.f.put (x.ev s.f) q }
  | .ld q h k :: l, s => runU l { s with f := s.f.put (rd s.m (h.ev s.f * 256 + k.ev s.f)) q }
  | .st h k v :: l, s => runU l { s with m := wr s.m (h.ev s.f * 256 + k.ev s.f) (v.ev s.f) }
  | .push x :: l, s => runU l { s with sp := w16 (s.sp + 65535), m := wr s.m (w16 (s.sp + 65535)) (x.ev s.f) }
  | .pop q :: l, s => runU l { s with sp := w16 (s.sp + 1), f := s.f.put (rd s.m s.sp) q }
  | .incsp :: l, s => runU l { s with sp := w16 (s.sp + 1) }
  | .setsp n :: l, s => runU l { s with sp := n }
  | .xy :: l, s => runU l { s with f := s.f.put (Bus.xy s.m &&& 0x28) .xf }
  | .when x :: l, s => bif Nat.beq (x.ev s.f) 1 then runU l s else s
  | .goto n :: l, s => runU l { s with pc := n }
  | .jump h k :: l, s => runU l { s with pc := h.ev s.f * 256 + k.ev s.f }

/-- The micro-operations of the instruction at `pc`, and the address after it. -/
def code (f : Nat → Nat) (pc : Nat) : Option (List U × Nat) :=
  match decode f pc with
  | some (i, nx) => (micro pc nx i).map (·, nx)
  | none => none

/-- One instruction, or `none` for an opcode outside this model. -/
def step (s : St μ) : Option (St μ) :=
  (code (rd s.m) s.pc).map fun r => runU r.1 { s with pc := r.2 }
end
end DK
