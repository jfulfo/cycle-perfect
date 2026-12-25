import Mach.Atari

/-!
# A symbolic executor for the console, with its soundness proof

Adapted from the Dragster project next door (`dragster/Dragster/Machine/Sym.lean`).  New here: table reads from
the ROM with an unknown index, the overflow flag, decimal subtraction, and `Known`: a chip register whose value is
fixed for a while is an expression like any RAM cell (cells 256 and up).

A symbolic state describes many machine states at once.  `ρ` is the RAM at the start of a piece of code; an
expression `E` is a function of `ρ`; `none` means "could be anything" (for instance what a chip answered).
`run` executes until it reaches one of the `stop` addresses, splitting at branches it cannot decide.
`run_sound` says that every real execution is covered.  The executor is run by the Lean kernel.
-/

namespace Mach.Sym
open Mos Atari

inductive U where
  | isZero | bit7 | bit6 | bit0 | inc | dec
deriving DecidableEq, Repr

inductive B where
  | and | or | xor | shl | shr | cmpCarry | cmpDiff
deriving DecidableEq, Repr

inductive T where
  | addVal | addCarry | subVal | subCarry | daddVal | daddCarry | dsubVal
deriving DecidableEq, Repr

inductive E where
  | lit (n : Nat)
  | cell (i : Nat)
  | un (f : U) (a : E)
  | bi (f : B) (a b : E)
  | tr (f : T) (a b c : E)
  /-- the ROM byte at `base + a` -/
  | tab (base : Nat) (a : E)
deriving DecidableEq, Repr

def U.ev : U → Nat → Nat
  | .isZero, a => (Mos.isZero a).toNat
  | .bit7, a => (Mos.bit7 a).toNat
  | .bit6, a => (Mos.bit6 a).toNat
  | .bit0, a => (Mos.bit0 a).toNat
  | .inc, a => Mos.inc a
  | .dec, a => Mos.dec a

def B.ev : B → Nat → Nat → Nat
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .shl, a, b => Mos.shl a b
  | .shr, a, b => Mos.shr a b
  | .cmpCarry, a, b => (Mos.cmpCarry a b).toNat
  | .cmpDiff, a, b => Mos.cmpDiff a b

def T.ev : T → Nat → Nat → Nat → Nat
  | .addVal, a, b, c => Mos.addVal a b c
  | .addCarry, a, b, c => (Mos.addCarry a b c).toNat
  | .subVal, a, b, c => Mos.subVal a b c
  | .subCarry, a, b, c => (Mos.subCarry a b c).toNat
  | .daddVal, a, b, c => Mos.daddVal a b c
  | .daddCarry, a, b, c => (Mos.daddCarry a b c).toNat
  | .dsubVal, a, b, c => Mos.dsubVal a b c

def E.ev (rom : Nat) (ρ : Nat → Nat) : E → Nat
  | .lit n => n
  | .cell i => ρ i
  | .un f a => f.ev (a.ev rom ρ)
  | .bi f a b => f.ev (a.ev rom ρ) (b.ev rom ρ)
  | .tr f a b c => f.ev (a.ev rom ρ) (b.ev rom ρ) (c.ev rom ρ)
  | .tab o a => romByte rom ((o + a.ev rom ρ) % 4096)

/-- A quick equality test. -/
def E.same : E → E → Bool
  | .lit a, .lit b => Nat.beq a b
  | .cell a, .cell b => Nat.beq a b
  | .un f a, .un g b => (f == g) && a.same b
  | .bi f a a', .bi g b b' => (f == g) && a.same b && a'.same b'
  | .tr f a a' a'', .tr g b b' b'' => (f == g) && a.same b && a'.same b' && a''.same b''
  | .tab o a, .tab o' b => Nat.beq o o' && a.same b
  | _, _ => false

theorem E.same_eq : ∀ {a b : E}, a.same b = true → a = b := by
  intro a
  induction a with
  | lit n => intro b h; cases b <;> simp [E.same] at h; rw [h]
  | cell n => intro b h; cases b <;> simp [E.same] at h; rw [h]
  | un f a ih => intro b h; cases b <;> simp [E.same] at h; rw [h.1, ih h.2]
  | bi f a a' ih ih' => intro b h; cases b <;> simp [E.same] at h; rw [h.1.1, ih h.1.2, ih' h.2]
  | tr f a a' a'' ih ih' ih'' =>
    intro b h; cases b <;> simp [E.same] at h; rw [h.1.1.1, ih h.1.1.2, ih' h.1.2, ih'' h.2]
  | tab o a ih => intro b h; cases b <;> simp [E.same] at h; rw [h.1, ih h.2]

/-- A symbolic value; `none` is "anything". -/
abbrev V := Option E

/-- `v` describes the number `n`. -/
def Rel (rom : Nat) (ρ : Nat → Nat) (v : V) (n : Nat) : Prop := ∀ e, v = some e → e.ev rom ρ = n

abbrev Facts := List (E × Nat)

def Facts.Hold (rom : Nat) (ρ : Nat → Nat) (fs : Facts) : Prop := ∀ e n, (e, n) ∈ fs → e.ev rom ρ = n

/-- Use a known fact about an expression. -/
def look : Facts → E → E
  | [], e => e
  | (e', n) :: fs, e => bif e'.same e then .lit n else look fs e

theorem look_ev {rom : Nat} {ρ : Nat → Nat} : ∀ {fs : Facts}, fs.Hold rom ρ → ∀ e, (look fs e).ev rom ρ = e.ev rom ρ := by
  intro fs
  induction fs with
  | nil => intro _ _; rfl
  | cons p fs ih =>
    intro h e
    obtain ⟨e', n⟩ := p
    unfold look
    cases hs : e'.same e with
    | true =>
      rw [Bool.cond_true, ← E.same_eq hs]; exact (h e' n (List.mem_cons_self ..)).symm
    | false => rw [Bool.cond_false]; exact ih (fun a m hm => h a m (List.mem_cons_of_mem _ hm)) e

def mkU (fs : Facts) (f : U) : V → V
  | none => none
  | some (.lit n) => some (.lit (f.ev n))
  | some e => some (look fs (.un f e))

def mkB (fs : Facts) (f : B) : V → V → V
  | some (.lit m), some (.lit n) => some (.lit (f.ev m n))
  | some a, some b =>
    if f = .and ∧ b = .lit 0 then some (.lit 0) else some (look fs (.bi f a b))
  | _, _ => none

def mkT (fs : Facts) (f : T) : V → V → V → V
  | some (.lit m), some (.lit n), some (.lit k) => some (.lit (f.ev m n k))
  | some a, some b, some c => some (look fs (.tr f a b c))
  | _, _, _ => none

section
variable {rom : Nat} {ρ : Nat → Nat} {fs : Facts}

theorem Rel.none (n : Nat) : Rel rom ρ none n := by intro e h; cases h
theorem Rel.lit (n : Nat) : Rel rom ρ (some (.lit n)) n := by intro e h; cases h; rfl

theorem mkU_rel (hf : fs.Hold rom ρ) (f : U) {a : V} {x : Nat} (ha : Rel rom ρ a x) :
    Rel rom ρ (mkU fs f a) (f.ev x) := by
  unfold mkU
  split
  · exact Rel.none _
  · have := ha _ rfl; simp only [E.ev] at this; rw [← this]; exact Rel.lit _
  · rename_i e _
    intro e' h; cases h
    rw [look_ev hf, E.ev, ha _ rfl]

theorem mkB_rel (hf : fs.Hold rom ρ) (f : B) {a b : V} {x y : Nat} (ha : Rel rom ρ a x) (hb : Rel rom ρ b y) :
    Rel rom ρ (mkB fs f a b) (f.ev x y) := by
  unfold mkB
  split
  · have h1 := ha _ rfl; have h2 := hb _ rfl
    simp only [E.ev] at h1 h2; rw [← h1, ← h2]; exact Rel.lit _
  · have h1 := ha _ rfl; have h2 := hb _ rfl
    split
    · rename_i h
      obtain ⟨hand, hzero⟩ := h
      subst hand hzero
      simp only [E.ev] at h2
      intro e h; cases h
      rw [← h2]; simp [E.ev, B.ev]
    · intro e' h; cases h
      rw [look_ev hf, E.ev, h1, h2]
  · exact Rel.none _

theorem mkT_rel (hf : fs.Hold rom ρ) (f : T) {a b c : V} {x y z : Nat} (ha : Rel rom ρ a x) (hb : Rel rom ρ b y)
    (hc : Rel rom ρ c z) : Rel rom ρ (mkT fs f a b c) (f.ev x y z) := by
  unfold mkT
  split
  · have h1 := ha _ rfl; have h2 := hb _ rfl; have h3 := hc _ rfl
    simp only [E.ev] at h1 h2 h3; rw [← h1, ← h2, ← h3]; exact Rel.lit _
  · have h1 := ha _ rfl; have h2 := hb _ rfl; have h3 := hc _ rfl
    intro e' h; cases h
    rw [look_ev hf, E.ev, h1, h2, h3]
  · exact Rel.none _
end

/-- Symbolic RAM: the cells written since the start; every other cell `i` still holds `ρ i`. -/
abbrev Cells := List (Nat × V)

def getCell : Cells → Nat → V
  | [], i => some (.cell i)
  | (j, v) :: cs, i => bif Nat.beq i j then v else getCell cs i

def setCell : Cells → Nat → V → Cells
  | [], i, v => [(i, v)]
  | (j, w) :: cs, i, v => bif Nat.beq i j then (j, v) :: cs else (j, w) :: setCell cs i v

theorem nbeq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases h' : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true h') h

theorem getCell_setCell (cs : Cells) (i j : Nat) (v : V) :
    getCell (setCell cs i v) j = bif Nat.beq j i then v else getCell cs j := by
  induction cs with
  | nil => simp [setCell, getCell]
  | cons p cs ih =>
    obtain ⟨k, w⟩ := p
    simp only [setCell]
    by_cases h1 : i = k
    · subst h1
      simp only [Nat.beq_refl, Bool.cond_true, getCell]
      cases Nat.beq j i <;> rfl
    · have h1' : Nat.beq i k = false := nbeq_false h1
      simp only [h1', Bool.cond_false, getCell, ih]
      by_cases h2 : j = k
      · subst h2
        have : Nat.beq j i = false := nbeq_false fun h => h1 h.symm
        simp [this]
      · have h2' : Nat.beq j k = false := nbeq_false h2
        simp [h2']

/-- Symbolic state.  The interrupt flag is not tracked. -/
structure SState where
  a : V
  x : V
  y : V
  sp : V
  pc : Nat
  c : V
  z : V
  d : V
  n : V
  v : V
  cells : Cells
  facts : Facts
deriving DecidableEq, Repr

/-- The registers and flags of `σ` describe those of `r`. -/
structure Regs (rom : Nat) (ρ : Nat → Nat) (σ : SState) (r : Cpu) : Prop where
  a : Rel rom ρ σ.a r.a
  x : Rel rom ρ σ.x r.x
  y : Rel rom ρ σ.y r.y
  sp : Rel rom ρ σ.sp r.sp
  c : Rel rom ρ σ.c r.c.toNat
  z : Rel rom ρ σ.z r.z.toNat
  d : Rel rom ρ σ.d r.d.toNat
  n : Rel rom ρ σ.n r.n.toNat
  v : Rel rom ρ σ.v r.v.toNat

/-- The symbolic state `σ` describes the machine state `s`.  `ρ i` for `i < 128` was the RAM at the start; larger `i`
are names for chip registers and the like. -/
structure SRel (rom : Nat) (ρ : Nat → Nat) (σ : SState) (s : State) : Prop where
  regs : Regs rom ρ σ s.cpu
  pc : s.cpu.pc = σ.pc
  ram : ∀ i, i < 128 → Rel rom ρ (getCell σ.cells i) (s.ram i)
  facts : σ.facts.Hold rom ρ

/-- Names for the two chip registers that hold still during a frame: joysticks and console switches.  Of the fire button only bit 7 holds still
(the TIA does not drive the lower six); see `sFire`. -/
def chipCell (addr : Nat) : V :=
  bif Nat.beq addr 0x280 then some (.cell 256)
  else bif Nat.beq addr 0x282 then some (.cell 257) else none

/-- What the names mean. -/
structure Known (ρ : Nat → Nat) (io : Io) : Prop where
  sticks : io 0x280 % 256 = ρ 256
  switches : io 0x282 % 256 = ρ 257
  fire : Mos.bit7 (io 0x0C % 256) = Mos.bit7 (ρ 258)

/-- Symbolic read. -/
def srd (rom : Nat) (cs : Cells) (addr : Nat) : V :=
  match select addr with
  | .rom o => some (.lit (romByte rom o))
  | .ram c => getCell cs c
  | .chips => chipCell addr

/-- A byte of the program itself. -/
def prog (rom : Nat) (addr : Nat) : Option Nat :=
  match select addr with
  | .rom o => some (romByte rom o)
  | _ => none

def swr (cs : Cells) (addr : Nat) (v : V) : Cells :=
  match select addr with
  | .ram c => setCell cs c v
  | _ => cs

def litOf : V → Option Nat
  | some (.lit n) => some n
  | _ => none

/-- A table of 256 bytes from `base` on lies in the ROM without wrapping round. -/
def inRom (base : Nat) : Bool := Nat.beq (base % 8192 / 4096) 1 && Nat.ble (base % 4096 + 255) 4095 && Nat.ble (base + 255) 65535

/-- Read of a ROM table with an index that is not a literal. -/
def sTab (rom : Nat) (σ : SState) : Md → V
  | .absx => match prog rom ((σ.pc + 1) % 65536), prog rom ((σ.pc + 2) % 65536), σ.x with
    | some l, some h, some e => bif inRom (l + 256 * h) then some (.tab (l + 256 * h) e) else none
    | _, _, _ => none
  | .absy => match prog rom ((σ.pc + 1) % 65536), prog rom ((σ.pc + 2) % 65536), σ.y with
    | some l, some h, some e => bif inRom (l + 256 * h) then some (.tab (l + 256 * h) e) else none
    | _, _, _ => none
  | .izy => match prog rom ((σ.pc + 1) % 65536) with
    | some p => match litOf (srd rom σ.cells p), litOf (srd rom σ.cells ((p + 1) % 256)), σ.y with
      | some l, some h, some e => bif inRom (l + 256 * h) then some (.tab (l + 256 * h) e) else none
      | _, _, _ => none
    | none => none
  | _ => none

/-- Operand address, if it is known. -/
def sAddr (rom : Nat) (σ : SState) : Md → Option Nat
  | .imp | .acc => some 0
  | .imm => some ((σ.pc + 1) % 65536)
  | .zp => prog rom ((σ.pc + 1) % 65536)
  | .zpx => do return ((← prog rom ((σ.pc + 1) % 65536)) + (← litOf σ.x)) % 256
  | .zpy => do return ((← prog rom ((σ.pc + 1) % 65536)) + (← litOf σ.y)) % 256
  | .rel => do
    let o ← prog rom ((σ.pc + 1) % 65536)
    return (σ.pc + 2 + o + bif Nat.ble 128 o then 65280 else 0) % 65536
  | .abs => do
    return (← prog rom ((σ.pc + 1) % 65536)) + 256 * (← prog rom ((σ.pc + 2) % 65536))
  | .absx => do
    return ((← prog rom ((σ.pc + 1) % 65536)) + 256 * (← prog rom ((σ.pc + 2) % 65536)) + (← litOf σ.x)) % 65536
  | .absy => do
    return ((← prog rom ((σ.pc + 1) % 65536)) + 256 * (← prog rom ((σ.pc + 2) % 65536)) + (← litOf σ.y)) % 65536
  | _ => none

def SState.nz (σ : SState) (v : V) : SState :=
  { σ with z := mkU σ.facts .isZero v, n := mkU σ.facts .bit7 v }

def sRead (σ : SState) (b : V) : Mn → Option SState
  | .LDA => some { σ.nz b with a := b }
  | .LDX => some { σ.nz b with x := b }
  | .LDY => some { σ.nz b with y := b }
  | .AND => let r := mkB σ.facts .and σ.a b; some { σ.nz r with a := r }
  | .ORA => let r := mkB σ.facts .or σ.a b; some { σ.nz r with a := r }
  | .EOR => let r := mkB σ.facts .xor σ.a b; some { σ.nz r with a := r }
  | .ADC =>
    match litOf σ.d with
    | some 0 =>
      let r := mkT σ.facts .addVal σ.a b σ.c
      some { σ.nz r with a := r, c := mkT σ.facts .addCarry σ.a b σ.c, v := none }
    | some 1 => some { σ with
        a := mkT σ.facts .daddVal σ.a b σ.c, c := mkT σ.facts .daddCarry σ.a b σ.c, z := none, n := none, v := none }
    | _ => none
  | .SBC =>
    match litOf σ.d with
    | some 0 =>
      let r := mkT σ.facts .subVal σ.a b σ.c
      some { σ.nz r with a := r, c := mkT σ.facts .subCarry σ.a b σ.c, v := none }
    | some 1 => some { σ.nz (mkT σ.facts .subVal σ.a b σ.c) with
        a := mkT σ.facts .dsubVal σ.a b σ.c, c := mkT σ.facts .subCarry σ.a b σ.c, v := none }
    | _ => none
  | .CMP => some { σ.nz (mkB σ.facts .cmpDiff σ.a b) with c := mkB σ.facts .cmpCarry σ.a b }
  | .CPX => some { σ.nz (mkB σ.facts .cmpDiff σ.x b) with c := mkB σ.facts .cmpCarry σ.x b }
  | .CPY => some { σ.nz (mkB σ.facts .cmpDiff σ.y b) with c := mkB σ.facts .cmpCarry σ.y b }
  | .BIT => some { σ with
      z := mkU σ.facts .isZero (mkB σ.facts .and σ.a b), n := mkU σ.facts .bit7 b, v := mkU σ.facts .bit6 b }
  | _ => none

/-- `BIT` of the fire button: the sign is that of cell 258; the other two flags are unknown already. -/
def sFire (σ : SState) (ea : Option Nat) (mn : Mn) (τ : SState) : SState :=
  match mn, ea with
  | .BIT, some a => bif Nat.beq a 0x0C then { τ with n := mkU σ.facts .bit7 (some (.cell 258)) } else τ
  | _, _ => τ

def sStore (σ : SState) : Mn → Option V
  | .STA => some σ.a
  | .STX => some σ.x
  | .STY => some σ.y
  | _ => none

def sRmw (fs : Facts) (c b : V) : Mn → Option (V × V)
  | .ASL => some (mkB fs .shl b (some (.lit 0)), mkU fs .bit7 b)
  | .ROL => some (mkB fs .shl b c, mkU fs .bit7 b)
  | .LSR => some (mkB fs .shr b (some (.lit 0)), mkU fs .bit0 b)
  | .ROR => some (mkB fs .shr b c, mkU fs .bit0 b)
  | .INC => some (mkU fs .inc b, c)
  | .DEC => some (mkU fs .dec b, c)
  | _ => none

def sImplied (σ : SState) : Mn → Option SState
  | .NOP => some σ
  | .TAX => some { σ.nz σ.a with x := σ.a }
  | .TAY => some { σ.nz σ.a with y := σ.a }
  | .TXA => some { σ.nz σ.x with a := σ.x }
  | .TYA => some { σ.nz σ.y with a := σ.y }
  | .TSX => some { σ.nz σ.sp with x := σ.sp }
  | .TXS => some { σ with sp := σ.x }
  | .INX => let r := mkU σ.facts .inc σ.x; some { σ.nz r with x := r }
  | .INY => let r := mkU σ.facts .inc σ.y; some { σ.nz r with y := r }
  | .DEX => let r := mkU σ.facts .dec σ.x; some { σ.nz r with x := r }
  | .DEY => let r := mkU σ.facts .dec σ.y; some { σ.nz r with y := r }
  | .CLC => some { σ with c := some (.lit 0) }
  | .SEC => some { σ with c := some (.lit 1) }
  | .CLD => some { σ with d := some (.lit 0) }
  | .SED => some { σ with d := some (.lit 1) }
  | .CLI | .SEI => some σ
  | .CLV => some { σ with v := some (.lit 0) }
  | _ => none

/-- The flag a branch looks at, and the value for which it is taken. -/
def sBranch (σ : SState) : Mn → Option (V × Nat)
  | .BCC => some (σ.c, 0)
  | .BCS => some (σ.c, 1)
  | .BNE => some (σ.z, 0)
  | .BEQ => some (σ.z, 1)
  | .BPL => some (σ.n, 0)
  | .BMI => some (σ.n, 1)
  | .BVC => some (σ.v, 0)
  | .BVS => some (σ.v, 1)
  | _ => none

def sOther (rom : Nat) (σ : SState) (ea : Nat) : Mn → Option SState
  | .JMP => some { σ with pc := ea }
  | .JSR => do
    let sp ← litOf σ.sp
    let r := (σ.pc + 2) % 65536
    let lo ← prog rom ((σ.pc + 1) % 65536)
    let hi ← prog rom r
    let cs := swr σ.cells (stk sp) (some (.lit (r / 256)))
    let cs := swr cs (stk (dec sp)) (some (.lit (r % 256)))
    return { σ with pc := lo + 256 * hi, sp := some (.lit (dec (dec sp))), cells := cs }
  | .RTS => do
    let sp ← litOf σ.sp
    let lo ← litOf (srd rom σ.cells (stk (inc sp)))
    let hi ← litOf (srd rom σ.cells (stk (inc (inc sp))))
    return { σ with pc := (lo + 256 * hi + 1) % 65536, sp := some (.lit (inc (inc sp))) }
  | _ => none

/-- One symbolic instruction: the possible outcomes, or `none` if the executor cannot handle it. -/
def symStep (rom : Nat) (σ : SState) : Option (List SState) := do
  let op ← prog rom σ.pc
  let (mn, md) ← decode op
  let next := (σ.pc + md.len) % 65536
  match mn.kind with
  | .read =>
    let b := match sAddr rom σ md with
      | some ea => srd rom σ.cells ea
      | none => sTab rom σ md
    let τ ← sRead σ b mn
    return [{ sFire σ (sAddr rom σ md) mn τ with pc := next }]
  | .store =>
    let ea ← sAddr rom σ md
    let b ← sStore σ mn
    return [{ σ with pc := next, cells := swr σ.cells ea b }]
  | .rmw =>
    match md with
    | .acc =>
      let r ← sRmw σ.facts σ.c σ.a mn
      return [{ σ.nz r.1 with a := r.1, c := r.2, pc := next }]
    | _ =>
      let ea ← sAddr rom σ md
      let r ← sRmw σ.facts σ.c (srd rom σ.cells ea) mn
      return [{ σ.nz r.1 with c := r.2, pc := next, cells := swr σ.cells ea r.1 }]
  | .implied =>
    let τ ← sImplied σ mn
    return [{ τ with pc := next }]
  | .branch =>
    let ea ← sAddr rom σ md
    let (f, t) ← sBranch σ mn
    match f.map (look σ.facts) with
    | none => return [{ σ with pc := ea }, { σ with pc := next }]
    | some (.lit n) => return [{ σ with pc := bif Nat.beq n t then ea else next }]
    | some e => return [{ σ with pc := ea, facts := (e, t) :: σ.facts },
        { σ with pc := next, facts := (e, 1 - t) :: σ.facts }]
  | .other =>
    let ea := match md with
      | .imp => some 0
      | .abs => sAddr rom σ .abs
      | _ => none
    let τ ← sOther rom σ (← ea) mn
    return [τ]

end Mach.Sym
