import DKL.Board
import DK.Rom
/-! The inputs, and the calculation that `DKL/Loop.lean` rests on. -/
namespace DKL
/-- one letter per frame: stick and jump button, coin and start button -/
def letter (c : Char) : Option Input :=
  if c == '.' then some (0x00, 0) else if c == 'r' then some (0x01, 0) else if c == 'l' then some (0x02, 0) else if c == 'u' then some (0x04, 0)
  else if c == 'd' then some (0x08, 0) else if c == 'j' then some (0x10, 0) else if c == 'R' then some (0x11, 0) else if c == 'L' then some (0x12, 0)
  else if c == 'c' then some (0x00, 0x80) else if c == 's' then some (0x00, 0x04) else none
def inputs (s : String) : List Input := s.toList.filterMap letter
/-- 329,992 frames from power-on: one coin, one game, to the point where the loop begins -/
def start : List Input := inputs (include_str "../start.txt")
/-- the loop: 589,824 frames -/
def lap : List Input := inputs (include_str "../lap.txt")
/-- the user's ROM (its SHA-1 values are checked in DK/Rom0.lean to DK/Rom3.lean) -/
def rom : ByteArray := ⟨(Array.range 16384).map fun i => (DK.rom >>> (8 * i) % 256).toUInt8⟩
/-- the state and the points where the loop begins -/
noncomputable def begin_ : M × Nat := play 4 (powerOn rom, 0) start
/-- a function, so that it runs only when it is asked for -/
def check (_ : Unit) : Bool :=
  let x := play 4 (powerOn rom, 0) start
  start.length == 329992 && lap.length == 589824 && x.2 == 1153500 && !x.1.bad && x.1.mem.get! 0x600A == 0x0C && x.1.mem.get! 0x6227 == 1 && x.1.mem.get! 0x6229 == 1 &&
    decide (play 4 (x.1, 0) lap = (x.1, 2000000))
end DKL
