import Dragster.Machine.Eval
import Cartridge.Rom

/-!
# Everything the program does except the race logic itself

`display` lists descriptions of the program points of the picture-drawing code, the sound code, the tilt
code, the random number generator and the rev-counter code.  `display_closed` (checked by the kernel, by
running the cartridge symbolically) says: from each of them the program always gets to another one, or to
the race logic, and never touches the RAM cells `keep` on the way.
-/

namespace Dragster.Cartridge
open Dragster Sym Mos Atari

/-- The RAM cells (minus `$80`) that the race depends on: frame counter `$81`, countdown `$8D`, RPM `$A8`,
clock `$B3`-`$B8`, idle counter `$B9`, position `$BA`, speed `$C0`, fraction `$C2`, gear `$CC`, blown `$CE`,
finished `$D2`, picture `$D4`, last stick `$D6` (for both players). -/
def keep : List Nat :=
  [1, 13, 40, 41, 51, 52, 53, 54, 55, 56, 57, 58, 59, 64, 65, 66, 67, 76, 77, 78, 79, 82, 83, 84, 85, 86, 87]

/-- Where symbolic runs of this part stop: loop heads and points where paths meet again. -/
def stops : Nat → Bool := memN [0xF016, 0xF030, 0xF03A, 0xF046, 0xF07E, 0xF0A0, 0xF195, 0xF1BD, 0xF1CA,
  0xF1D9, 0xF209, 0xF226, 0xF257, 0xF271, 0xF27F, 0xF285, 0xF29A, 0xF466, 0xF480, 0xF485, 0xF48F, 0xF49A,
  0xF4A4, 0xF4D1, 0xF509, 0xF513, 0xF7D2]

/-- "Program counter `pc`, X = `$8F` = player `p`, stack empty, binary mode; anything else unknown." -/
def at' (pc p : Nat) : SState :=
  { a := none, x := some (.lit p), y := none, sp := some (.lit 255), pc := pc, c := none, z := none
    d := some (.lit 0), n := none, cells := [(15, some (.lit p))], facts := [] }

/-- Top of the main loop with `$8F` = `p`. -/
def top (p : Nat) : SState := { at' 0xF016 p with x := none }

/-- The start of the sound and race logic. -/
def logic : SState := { at' 0xF226 0 with x := none, cells := [] }

/-- "The lowest bit of the frame counter is `p`." -/
def parity (p : Nat) : Facts := [(.bi .and (.cell 1) (.lit 1), p)]

def display : List SState := eval_states% explore ntsc stops (memN [0xF226, 0xF29A]) (memN [0xF030, 0xF03A])
  [15, 42, 14, 124, 125, 126, 127] [] [top 0, top 1, at' 0xF466 0, at' 0xF466 1] []

/-- The sound code, for a frame of player `p`. -/
def sound (p : Nat) : List SState := [0xF257, 0xF271, 0xF27F, 0xF285, 0xF29A].map fun pc =>
  { at' pc p with facts := parity p }

theorem display_closed :
    closes ntsc stops 3000 keep (display.filter fun t => !Nat.beq t.pc 0xF226) (logic :: display) = true := by
  decide +kernel

theorem sound_closed : ∀ p, p < 2 →
    closes ntsc stops 3000 keep
      ({ logic with facts := parity p } :: (sound p).filter fun t => !Nat.beq t.pc 0xF29A) (sound p) = true := by
  decide +kernel

end Dragster.Cartridge
