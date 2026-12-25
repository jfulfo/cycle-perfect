import Barn.Rules
/-!
# The cartridge's tables as numbers

Contacts are stored as rows of 256 bits, one bit for each x.
-/
namespace Barn

/-- Bit `x` of row `row`. -/
def rowBit (t row x : Nat) : Bool := decide (x < 256) && (t >>> (256 * row) % 2 ^ 256).testBit x

def byte (rom a : Nat) : Nat := rom >>> (8 * a) % 256

/-- The world of a cartridge: `rom` holds the 4096 bytes, the other three numbers the contacts.  The two tables for the
second copy of a goose are only ever read with 4 where the result matters: a lane has type 0 or 4. -/
def worldOf (rom mill barn goose : Nat) : World where
  kind i := byte rom (0xC00 + i)
  mill y x pa wa := (decide (20 ≤ y) && decide (y < 126) && decide (pa < 3) && decide (wa < 3)) &&
    rowBit mill (((y - 20) * 3 + pa) * 3 + wa) x
  barn y x pa := (decide (20 ≤ y) && decide (y < 126) && decide (pa < 3)) && rowBit barn ((y - 20) * 3 + pa) x
  goose k y x two ga pa :=
    (decide (1 ≤ k) && decide (k < 4) && decide (20 ≤ y) && decide (y < 126) && decide (ga < 3) && decide (pa < 3)) &&
    rowBit goose (((((k - 1) * 106 + (y - 20)) * 2 + two.toNat) * 3 + ga) * 3 + pa) x
  gooseLimit i := if i = 4 then byte rom (0xD06 + 4) else 0
  gooseNext i := if i = 4 then byte rom (0xD01 + 4) else 1
  gooseType i := byte rom (0xD00 + byte rom 0xCEC + i)
  gooseBit i := byte rom (0xCF0 + i)
  gooseLaunch i := byte rom (0xD00 + byte rom 0xCE8 + i)
  gooseAnim i := byte rom (0xEBA + i)

/-- Reads the table file written by `tables` in `tools/tables/model.h` (one byte for each contact) into rows. -/
def packRows (tab : ByteArray) (base rows width : Nat) (pos : Nat → Nat → Nat) : Nat := Id.run do
  let mut acc := 0
  for r' in [0:rows] do
    let r := rows - 1 - r'
    let mut row := 0
    for x' in [0:width] do
      let x := width - 1 - x'
      row := 2 * row + (if tab.get! (base + pos r x) != 0 then 1 else 0)
    acc := acc <<< 256 ||| row
  return acc

def packMill (tab : ByteArray) : Nat :=
  packRows tab 0 954 160 fun r x => ((r / 9 * 160 + x) * 3 + r / 3 % 3) * 3 + r % 3
def packBarn (tab : ByteArray) : Nat :=
  packRows tab (106 * 160 * 9) 318 184 fun r x => (r / 3 * 184 + x) * 3 + r % 3
def packGoose (tab : ByteArray) : Nat :=
  packRows tab (106 * 160 * 9 + 106 * 184 * 3) 5724 162 fun r x =>
    (((r / 18 * 162 + x) * 2 + r / 9 % 2) * 3 + r / 3 % 3) * 3 + r % 3
def packBytes (b : ByteArray) : Nat := b.toList.foldr (fun b acc => acc * 256 + b.toNat) 0

end Barn
