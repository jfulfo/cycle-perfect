import Mach.Cpu

/-!
# The Atari 2600 around the processor

Adapted from the Dragster project next door (`dragster/Dragster/Machine/Atari.lean`): a 4096-byte ROM, and the
chips' answers can be restricted (`Legal`).

The cartridge is a 4096-byte ROM.  There are 128 bytes of RAM.  Everything the TIA and RIOT chips answer
(joysticks, fire buttons, console switches, timer, collisions) is left open: before each instruction an
`Io` function is chosen, by whoever plays, and it says what every chip address reads during that
instruction.  Writes to the chips do nothing here.  So this model allows *more* behaviours than the real
console, which is the safe direction for "it is impossible to ...".
-/

namespace Mach.Atari
open Mos

/-- What each TIA or RIOT address would read. -/
abbrev Io := Nat → Nat

/-- What an address selects (the console decodes 13 address lines). -/
inductive Chip where
  | rom (offset : Nat)
  | ram (cell : Nat)
  | chips
deriving DecidableEq, Repr

def select (addr : Nat) : Chip :=
  bif Nat.beq (addr / 4096 % 2) 1 then .rom (addr % 4096)
  else bif Nat.beq (addr / 128 % 2) 0 then .chips
  else bif Nat.beq (addr / 512 % 2) 1 then .chips
  else .ram (addr % 128)

/-- Memory during one instruction.  The cartridge is one big number, lowest byte first. -/
structure Mem where
  rom : Nat
  ram : Nat → Nat
  io : Io

def romByte (rom offset : Nat) : Nat := rom >>> (8 * offset) % 256

def update (ram : Nat → Nat) (cell v : Nat) : Nat → Nat := fun i => bif Nat.beq i cell then v else ram i

instance : Bus Mem where
  rd m addr :=
    match select addr with
    | .rom o => romByte m.rom o
    | .ram c => m.ram c
    | .chips => m.io addr % 256
  wr m addr v :=
    match select addr with
    | .ram c => { m with ram := update m.ram c v }
    | _ => m

/-- Processor and RAM. -/
structure State where
  cpu : Cpu
  ram : Nat → Nat

/-- One instruction, given what the chips answer. -/
def next (rom : Nat) (io : Io) (s : State) : Option State :=
  (Mos.step s.cpu (⟨rom, s.ram, io⟩ : Mem)).map fun r => ⟨r.1, r.2.ram⟩

/-- Every register and RAM cell holds a byte. -/
structure State.Bytes (s : State) : Prop where
  a : s.cpu.a < 256
  x : s.cpu.x < 256
  y : s.cpu.y < 256
  sp : s.cpu.sp < 256
  ram : ∀ i, s.ram i < 256

/-- Power-on: the program counter comes from the reset vector `$FFFC`.  Nothing else is known. -/
def PowerOn (rom : Nat) (s : State) : Prop :=
  s.Bytes ∧ s.cpu.pc = romByte rom 0xFFC + 256 * romByte rom 0xFFD

end Mach.Atari
