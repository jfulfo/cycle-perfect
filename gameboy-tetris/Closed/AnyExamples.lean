/-
  The set `Start` is not empty talk: starts that are known to occur lie in it.
-/
import Closed.Tetris
import GBLean.AnyDiv
namespace GB.AnyExamples

def rom : ByteArray := TetrisClosed.rom
def filled (n : Nat) (v : UInt8) : ByteArray := ByteArray.mk (Array.replicate n v)

/-- the video memory the boot ROM leaves has the right size -/
theorem vram_size : (Machine.bootVram rom).size = 0x2000 := by native_decide

/-- the documented hand-off of DMG-CPU A, B and C, with the logo in video memory and all other memory 0 -/
def usualDMG : Start where
  model := .dmgABC
  div := 0xABC8
  pos := 0
  hpos := by decide
  vram := Machine.bootVram rom
  wram := filled 0x2000 0
  hram := filled 0x7F 0
  oam := filled 0xA0 0
  hvram := vram_size
  hwram := by simp [filled, ByteArray.size]
  hhram := by simp [filled, ByteArray.size]
  hoam := by simp [filled, ByteArray.size]

/-- **It is exactly the start of the older theorem** `GB.TetrisClosed.forever`. -/
theorem usual_is_powerOn : usualDMG.machine rom 0 = Machine.powerOn rom 0 := by native_decide

/-- SameBoy v1.0.5 with its own boot ROM: 4,432 clocks more on the divider, the
picture 1,081 M-cycles behind (measured, see README.md) -/
def sameBoy : Start := { usualDMG with div := 0xABC8 + 4432, pos := 17556 - 1081, hpos := by decide }

/-- it is on line 144, as SameBoy says, -/
theorem sameBoy_line : (sameBoy.machine rom 0).bus.line = 144 := by native_decide
/-- and the LCD goes off 35,533 M-cycles after the hand-off, as measured in SameBoy -/
theorem sameBoy_time : timeY rom .dmgABC sameBoy.pos = 35533 := by native_decide
/-- the usual start needs another time -/
theorem usual_time : timeY rom .dmgABC usualDMG.pos = 34453 := by native_decide

#print axioms usual_is_powerOn

end GB.AnyExamples
