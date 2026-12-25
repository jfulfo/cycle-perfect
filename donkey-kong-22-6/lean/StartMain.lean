import DK.StartCond
/-!
Runs the start condition of the theorem itself, `decide (StartCond s)`, on recorded states (see DK/StartCond.lean).
startcond FILE...   every record (4113 bytes) must satisfy it; then, for the first record of each file, wrong starts that must be refused.
-/
open DK DK.Row
def romOf (dir : String) : IO Nat := do  -- the ROM that was running, read again from the files, not taken from the theorem
  let mut n := 0; let mut i := 0
  for f in ["c_5et_g.bin", "c_5ct_g.bin", "c_5bt_g.bin", "c_5at_g.bin"] do
    for b in ← IO.FS.readBinFile (dir ++ "/" ++ f) do n := n + b.toNat <<< (8 * i); i := i + 1
  return n
def why (s : S) (T : Nat) (nm : String) : List String :=
  (if s.m.rom = rom then [] else ["another ROM"]) ++ (if s.pc = 0x2BD ∧ s.sp = 0x6C00 then [] else ["program counter or stack"]) ++
  (if Tm 0 s.m.ram then [] else ["timer"]) ++ (if NoHit s.m.ram then [] else ["hit"]) ++ (if StartMove s.m.ram then [] else ["Jumpman, rivets or hammers"]) ++
  (allCells.filter fun a => !decide (s.m.ram a < 256 ∧ (choiceC (cls T a) = false → gl T a % 256 ≤ s.m.ram a ∧ s.m.ram a ≤ gl T a / 256 % 256) ∧ Extra T a (s.m.ram a))).map
    fun a => s!"{nm}: cell {String.ofList (Nat.toDigits 16 a)} = {s.m.ram a}"
def main (args : List String) : IO UInt32 := do
  let R ← romOf (args.headD ".")
  let mut n := 0; let mut good := 0; let mut before := 0; let mut wrong := 0; let mut acc := 0; let mut tried := 0
  for f in args.drop 1 do
    let b ← IO.FS.readBinFile f
    let k := b.size / 4113
    let mut g := 0
    for i in [0:k] do
      let s := recorded R (b.extract (4113 * i) (4113 * (i + 1)))
      n := n + 1
      if s.m.ram 0x622D = 0 then before := before + 1
      if decide (StartCond s) then g := g + 1 else
        IO.println s!"  {f} record {i}: REFUSED {((if s.m.ram 0x622D = 0 then why s Seg.MA.T "before the bonus life" else why s Seg.MC.T "after the bonus life").take 6)}"
    good := good + g
    IO.println s!"{f}: {k} starts, {b.size % 4113} bytes over, condition holds for {g}"
    (← IO.getStdout).flush
    if k > 0 then
      let b0 := b.extract 0 4113
      let ch (i v : Nat) : ByteArray := b0.set! i (UInt8.ofNat v)
      let bad : List (String × S) := [
        ("Jumpman one pixel to the right", recorded R (ch 0x203 0x40)), ("already in the air", recorded R (ch 0x216 1)), ("one rivet missing", recorded R (ch 0x292 0)),
        ("seven rivets counted", recorded R (ch 0x290 7)), ("bonus one step higher", recorded R (ch 0x2B1 ((b0.get! 0x2B1).toNat + 1))), ("timer count larger", recorded R (ch 0x2B4 213)),
        ("hammer in hand", recorded R (ch 0x681 1)), ("hammer hit under way", recorded R (ch 0x350 1)), ("another level", recorded R (ch 0x229 21)), ("another screen", recorded R (ch 0x227 1)),
        ("not in play mode", recorded R (ch 0xA 0x0B)), ("stack not empty", recorded R (ch (0x1001 + 13) 0xFE)), ("another address", recorded R (ch (0x1001 + 15) 0xBE)),
        ("one ROM byte changed", recorded (R ^^^ 1 <<< (8 * 0x1E85)) b0)]
      for (nm, s) in bad do
        tried := tried + 1
        if decide (StartCond s) then acc := acc + 1; IO.println s!"  WRONG START ACCEPTED: {nm}"
      (← IO.getStdout).flush
      if wrong = 0 then
        wrong := 1
        -- every single cell of the first start: how many can be changed (lowest bit) without the condition noticing?
        let free := allCells.filter fun a => let i := if a < 0x6C00 then a - 0x6000 else if a = 0x6C00 then 0x1000 else a - 0x7400 + 0xC00
          decide (StartCond (recorded R (b0.set! i ((b0.get! i) ^^^ 1))))
        IO.println s!"  lowest bit of one cell changed, first start: refused for {allCells.length - free.length} of {allCells.length} cells (the others may vary in the condition)"
  IO.println s!"{n} recorded starts ({before} before the bonus life, {n - before} after): the condition holds for {good}; wrong starts accepted: {acc} of {tried}"
  return if good = n && acc = 0 && n > 0 then 0 else 1
