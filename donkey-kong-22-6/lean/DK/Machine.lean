import DK.Cpu
/-!
# The Donkey Kong board, as far as the program can see it

ROM at 0000-3FFF, work RAM 6000-6BFF, video RAM 7400-77FF, and the interrupt mask (written at 7D84).
Everything else that can be read (joystick, coin and service lines, switches, sprite RAM, unmapped addresses) returns a fresh
arbitrary byte every time: the theorems hold for all inputs, all switch settings and all luck.  The only restriction on inputs
is `Lines`.

Time is not modelled.  The vertical-blank interrupt may arrive between any two instructions while it is
enabled, so frames may be arbitrarily short or long.  This covers slowdown, the idle counter, wait states and DMA timing.  The one
assumption is `quiet`: an interrupt does not arrive in the first or last few instructions of the handler of the one before.

An opcode outside the CPU model, or a program counter outside the ROM, may lead to any state at all.
-/
namespace DK

def romb (R a : Nat) : Nat := R >>> (8 * a) % 256

structure Mem where
  rom : Nat
  ram : Nat → Nat
  /-- what the outside world answers during this instruction -/
  io : Nat → Nat
  x : Nat

/-- addresses kept in `Mem.ram`; the interrupt mask is kept at 6C00, which is not mapped on the board -/
def within (lo hi a : Nat) : Bool := Nat.ble lo a && Nat.blt a hi
theorem within_iff {lo hi a} : within lo hi a = true ↔ lo ≤ a ∧ a < hi := by
  simp only [within, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
def isRom (a : Nat) : Bool := within 0 0x4000 a
def isRam (a : Nat) : Bool := within 0x6000 0x6C00 a || within 0x7400 0x7800 a
def maskCell : Nat := 0x6C00

def upd (r : Nat → Nat) (a v : Nat) : Nat → Nat := fun b => bif Nat.beq b a then v else r b

/-- Input lines assumed to be off: bit 0 of 7D00 (service switch: the game would jump to a ROM that the board does not have)
and bit 6 of 7C00 and 7C80 (not connected; the game would restart). -/
def offBits (a : Nat) : Nat := bif Nat.beq a 0x7D00 then 1 else bif Nat.beq a 0x7C00 || Nat.beq a 0x7C80 then 64 else 0

instance : Bus Mem where
  rd m a := bif isRom a then romb m.rom a else bif isRam a then m.ram a else m.io a &&& (255 - offBits a)
  wr m a v := bif isRam a then { m with ram := upd m.ram a v }
    else bif Nat.beq a 0x7D84 then { m with ram := upd m.ram maskCell (v &&& 1) } else m
  xy m := m.x

abbrev S := St Mem

/-- First and last instructions of the interrupt handler. -/
def quiet (pc : Nat) : Bool := (Nat.ble 0x66 pc && Nat.ble pc 0x74) || (Nat.ble 0xDE pc && Nat.ble pc 0xDF)

/-- State at the first instruction of the interrupt handler. -/
def nmi (s : S) : S :=
  runU (uCall s.pc 0x66) s

inductive Next : S → S → Prop
  | instr (s : S) (io : Nat → Nat) (x : Nat) (us : List U) (nx : Nat) :
      s.pc < 0x3FFC → code (romb s.m.rom) s.pc = some (us, nx) →
      Next s (runU us { s with pc := nx, m := { s.m with io := io, x := x } })
  | nmi (s : S) : s.m.ram maskCell = 1 → quiet s.pc = false → Next s (nmi s)
  | wild (s s' : S) : (0x3FFC ≤ s.pc ∨ code (romb s.m.rom) s.pc = none) → Next s s'

end DK
