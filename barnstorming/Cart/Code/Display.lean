import Cart.Code.Base
/-!
# The picture

The drawing code in six parts, cut at the four places where the contact flags are stored and at the loop that packs a number into
the high half of `$E0`-`$E3`.  `parts` lists the program points
of each part; `parts_closed` (checked by the kernel, by running the cartridge symbolically) says that from each point the
program always gets to another one of the same part, and never touches the cells `keep` on the way.
-/
namespace Barn.Code
open Barn Mach Mos Atari Sym

/-- Where symbolic runs of this part stop: loop heads and points where paths meet again. -/
def stops : Nat → Bool := memN [0xF01B, 0xF059, 0xF077, 0xF092, 0xF09B, 0xF10A, 0xF12A, 0xF172, 0xF1D6, 0xF21B, 0xF22C, 0xF22F,
  0xF25B, 0xF28B, 0xF291, 0xF2B8, 0xF2CE, 0xF2E4, 0xF2F0, 0xF308, 0xF330, 0xF35E, 0xF371, 0xF390, 0xF3B3, 0xF3D4, 0xF40B, 0xF420,
  0xF442, 0xF456, 0xF485, 0xF4A9, 0xF4C7, 0xF501, 0xF561, 0xF57C, 0xFDC4]
def exits (j : Nat) : Nat → Bool := memN (if j = 0 then [0xF059] else [0xF2F0, 0xF485, 0xF57C])
def noX : Nat → Bool := memN [0xF01B, 0xF12A, 0xF172, 0xF21B, 0xF22C, 0xF22F, 0xF25B, 0xF28B, 0xF291, 0xF2B8, 0xF2CE, 0xF2E4, 0xF371, 0xF390, 0xF3B3,
  0xF3D4, 0xF40B, 0xF420, 0xF442, 0xF456, 0xF485, 0xF4A9, 0xF57C]
def noY : Nat → Bool := fun pc => !memN [0xF09B, 0xF501, 0xF561, 0xF4C7] pc

/-- At a latch: `X` and `$DB` hold the lane. -/
def lanePoint (pc k : Nat) : SState := { at' pc with x := some (.lit k), cells := [(0x5B, some (.lit k))] }

/-- The first point of each part. -/
def begins : Nat → SState
  | 0 => at' 0xF01B
  | 1 => { at' 0xF059 with x := some (.lit 0) }
  | 2 => lanePoint 0xF1D6 3
  | 3 => lanePoint 0xF1D6 2
  | 4 => lanePoint 0xF1D6 1
  | _ => at' 0xF4A9
/-- The last point of each part. -/
def ends : Nat → SState
  | 0 => { at' 0xF059 with x := some (.lit 3) }
  | 1 => lanePoint 0xF2F0 3
  | 2 => lanePoint 0xF2F0 2
  | 3 => lanePoint 0xF2F0 1
  | 4 => at' 0xF485
  | _ => at' 0xF57C

def find (j : Nat) : List SState :=
  explore rom mark stops (exits j) noX noY [0x5B, 0x7A, 0x7B, 0x7C, 0x7D, 0x7E, 0x7F] [] [begins j] []

def part0 : List SState := eval_states% find 0
def part1 : List SState := eval_states% find 1
def part2 : List SState := eval_states% find 2
def part3 : List SState := eval_states% find 3
def part4 : List SState := eval_states% find 4
def part5 : List SState := eval_states% find 5

def part : Nat → List SState
  | 0 => part0 | 1 => part1 | 2 => part2 | 3 => part3 | 4 => part4 | _ => part5

theorem parts_closed : ∀ j, j < 6 → closes rom mark stops 5000 keep ((part j).filter fun t => !exits j t.pc) (part j) = true := by
  decide +kernel

theorem parts_begin : ∀ j, j < 6 → begins j ∈ part j := by decide +kernel
theorem parts_end : ∀ j, j < 6 → ((part j).all fun t => !exits j t.pc || fits keep t (ends j)) = true := by decide +kernel
theorem parts_mark : ∀ j, j < 6 → ((part j).all fun t => !Nat.beq t.pc mark) = true := by decide +kernel

end Barn.Code
