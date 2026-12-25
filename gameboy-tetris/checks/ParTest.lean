/-
  partest ROM MOVIE COUNT [quick]: does `checkPar` give the verdict of `check`,
  and does it reject damaged snapshots, movies and ROMs?
  With `quick` the slow `check` itself is not run (the movie must be a good one).
-/
import GBLean
open GB
def flipBit (b : ByteArray) (i : Nat) (x : UInt8 := 1) : ByteArray := b.set! i (b.get! i ^^^ x)
def main (args : List String) : IO UInt32 := do
  let romf :: movf :: cnt :: more := args | IO.eprintln "partest ROM MOVIE COUNT [quick]"; return 2
  let rom ← IO.FS.readBinFile romf
  let mv ← IO.ofExcept ((Movie.parse rom (← IO.FS.readBinFile movf)).mapError IO.userError)
  let n := max 2 ((mv.pre.length + cnt.toNat! - 1) / cnt.toNat!)
  let snapB := (makeSnaps rom 0 mv.pre n).getD ByteArray.empty
  let sn := snapsOf rom snapB
  let bad ← IO.mkRef 0
  let test (name : String) (want got : Bool) : IO Unit := do
    unless want == got do bad.modify (· + 1)
    IO.println s!"{if want == got then "pass" else "FAIL"}  {name}: {if got then "accepted" else "rejected"}"
    (← IO.getStdout).flush
  let good := if more.isEmpty then check rom 0 mv else true
  IO.println s!"check: {if more.isEmpty then toString good else "not run"}; {sn.length} snapshots"
  test "pieces" good (checkPar rom 0 mv sn)
  if good && sn.length ≥ 2 then
    let one := 4 + snapSize
    let par (b : ByteArray) := checkPar rom 0 mv (snapsOf rom b)
    -- every group of fields: registers, hardware, clocks, VRAM, work RAM, OAM, high RAM, written-map
    for (name, i) in [("register A", 0), ("DMA position", 43), ("PC", 46), ("divider", 48), ("fault", 54), ("clock", 58),
        ("video RAM", 62 + 0x1234), ("work RAM", 62 + 0x2000 + 0x1FFF), ("OAM", 62 + 0x4000), ("high RAM", 62 + 0x40A0),
        ("written-map", 62 + 0x4120)] do
      test s!"one bit of the last snapshot flipped, {name}" false (par (flipBit snapB (one * (sn.length - 1) + 4 + i)))
    test "first snapshot one frame early" false (par (flipBit snapB 0 (snapB.get! 0 ^^^ (snapB.get! 0 - 1))))
    test "snapshots in the wrong order" false (checkPar rom 0 mv sn.reverse)
    test "snapshot with another ROM" false (checkPar rom 0 mv (sn.map fun p => (p.1, { p.2 with bus := { p.2.bus with rom := flipBit rom 0x7FFF } })))
    test "loop one frame short" false (checkPar rom 0 { mv with loop := mv.loop.drop 1 } sn)
    test "last frame of the prefix missing" false (checkPar rom 0 { mv with pre := mv.pre.dropLast } sn)
    test "empty loop" false (checkPar rom 0 { mv with loop := [] } sn)
    test "impossible ALWAYS watch" false (checkPar rom 0 { mv with watches := ⟨0xFF80, false, ByteArray.mk (Array.replicate 32 0)⟩ :: mv.watches } sn)
    test "impossible REACH watch" false (checkPar rom 0 { mv with watches := ⟨0xFF80, true, ByteArray.mk (Array.replicate 32 0)⟩ :: mv.watches } sn)
    test "opposite directions pressed" false (checkPar rom 0 { mv with pre := 3 :: mv.pre.drop 1 } sn)
    test "no snapshots" true (checkPar rom 0 mv [])
  let b ← bad.get
  IO.println (if b == 0 then "all as expected" else s!"{b} FAILED")
  return if b == 0 then 0 else 1
