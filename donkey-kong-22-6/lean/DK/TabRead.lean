import DK.Row
import DK.Tab.Data
/-! The tables, read from the strings of DK/Tab/Data.lean.  Nothing has to be proved about the reading: whatever comes out is checked row by row. -/
namespace DK.Row
def hexd (c : UInt8) : Nat := let n := c.toNat; if n < 58 then n - 48 else n - 87
def hexN (b : ByteArray) (i : Nat) : Nat → Nat | 0 => 0 | n + 1 => 16 * hexN b i n + hexd (b.get! (i + n))
/-- `n` cells of two digits -/
def readC (b : ByteArray) (i : Nat) : Nat → Nat | 0 => 0 | n + 1 => 65536 * readC b i n + (256 + hexN b (i + 2 * n) 2)
def readW (b : ByteArray) (i : Nat) : Nat := (List.range 9).foldl (fun s j => s + (let d := hexN b (i + 3 * j) 3; if d = 4095 then 20000 else d) <<< (16 * j)) 0
/-- the rivets of a flight: `-` not known, else flag and pictures -/
def readR (b : ByteArray) (i c : Nat) : Nat :=
  let f (j : Nat) : Nat := let d := b.get! (i + j); if d = 45 then 0 else 256 + (d.toNat - 48)
  let c := (List.range 8).foldl (fun c j => c * 65536 + f j) c
  [1, 3, 5, 7, 0, 2, 4, 6].foldl (fun c j => (List.range 3).foldl (fun c k => c * 65536 + (if f j = 0 then 0 else 256 + tileV (f j - 256) k)) c) c
def readTab (b : ByteArray) (cells : Nat) (riv : Bool) : Nat → Nat → Nat → Tab
  | 0, _, _ => .nil
  | m + 1, lo, n => if n = 0 then .nil else
    let len := 2 * cells + (if riv then 10 else 0) + 27
    let i := (lo + n / 2) * len
    let c := readC b i cells
    .node (readTab b cells riv m lo (n / 2)) (if riv then readR b (i + 2 * cells) c else c) (readW b (i + len - 27) + if riv then hexN b (i + len - 29) 2 <<< 144 else 0) (readTab b cells riv m (lo + n / 2 + 1) (n - n / 2 - 1))
def tabGround : Tab := readTab (String.join dataGround).toUTF8 14 false 20 0 numGround
def tabLadder : Tab := readTab (String.join dataLadder).toUTF8 17 false 20 0 numLadder
def tabFlight : Tab := readTab (String.join dataFlight).toUTF8 22 true 20 0 numFlight
/-! The checks take arguments: a constant would be computed whenever the compiled library is loaded.  The flights are checked in 32 parts (DK/Chk). -/
def checkGround (_ : Unit) : Bool := tabGround.all (rowG dataD tabGround tabLadder tabFlight groundL)
def checkLadder (_ : Unit) : Bool := tabLadder.all (rowG dataD tabGround tabLadder tabFlight ladderL)
def partOf (c : Nat) : Nat := c % 65521 % 32
/-- the check `p` only for the rows of part `i` -/
def onlyPart (p : Nat → Nat → Bool) (i c w : Nat) : Bool := bif Nat.beq (partOf c) i then p c w else true
def checkFlight (i : Nat) : Bool := tabFlight.all (onlyPart (rowF dataD tabGround tabLadder tabFlight) i)
/-- the start of the screen -/
def startCells : List (Nat × Nat) :=
  [(0x6200, 1), (0x6203, 0x3F), (0x6205, 0xF0), (0x620F, 1), (0x6215, 0), (0x6216, 0), (0x6217, 0), (0x6218, 0), (0x621E, 0), (0x621F, 0), (0x6220, 0), (0x6221, 0),
   (0x6222, 0), (0x6291, 1), (0x6290, 8), (0x6680, 1), (0x6681, 0), (0x6683, 0x1B), (0x6685, 0x8C), (0x6689, 3), (0x668A, 9), (0x6690, 1), (0x6691, 0), (0x6693, 0x7C),
   (0x6695, 0x64), (0x6699, 3), (0x669A, 9)] ++ (List.range 8).flatMap fun j => (0x6292 + j, 1) :: (List.range 3).map fun k => (tileA j + k, tileV 1 k)
def startN : Nat := startCells.foldl (fun n p => bif groundL.contains p.1 then put n p.1 p.2 else n) 0
def checkStart (_ : Unit) : Bool := inTab tabGround groundL startN (onlyW 8) 0
end DK.Row
