/- The checks of NesLean/Fill.lean as a program: the starts with unknown RAM, and single segments with marks, with times. usage: fillt DIR FIRST LAST -/
import NesLean.Fill
open NES
def main (args : List String) : IO UInt32 := do
  let d := args[0]!
  let m := ((← IO.FS.readFile (d ++ "/meta.txt")).splitOn " ").map fun s => s.trimAscii.toString.toNat!
  let g (i : Nat) := m.getD i 0
  let k := g 2
  let rom ← IO.FS.readBinFile (d ++ "/prg.bin")
  let snaps ← IO.FS.readBinFile (d ++ "/snaps.bin")
  let lo := args[1]!.toNat!; let hi := args[2]!.toNat!
  let mut fs : Array (Nat × ByteArray) := #[]
  for p in [lo / k : hi / k + 1] do
    let s := toString p
    fs := fs.push (p, ← IO.FS.readBinFile (d ++ "/inp" ++ (if p < 10 then "0" ++ s else s) ++ ".bin"))
  let file := fun p => ((fs.find? (·.1 == p)).map (·.2)).getD .empty
  let D : Data := { rom, fill := (g 3).toUInt8, align := (g 4).toUInt8, rule := (g 5).toUInt8, par := (g 6).toUInt8, vbl := (g 7).toUInt8, snaps, a := g 0, b := g 1, k, file }
  let mut bad := 0
  let n0 := 3
  for i in [0:5] do
    let mut o := s!"first difference at $75{i}: after {n0} pictures all values lead to one state: {D.startsT n0 i}; it reaches the start of segment"
    for j in [1:6] do o := o ++ s!" {j}: {D.joinT n0 j i}"
    IO.println o
  for i in [lo : hi + 1] do
    let t0 ← IO.monoMsNow
    let r := D.segm 1 i
    unless r do bad := bad + 1
    IO.println s!"segment {i} with marks: {r}, {(D.inp i).length} frames"
    let t1 ← IO.monoMsNow
    let r := D.seg i
    IO.println s!"  without marks: {r}"
    let t2 ← IO.monoMsNow
    IO.println s!"  {t1 - t0} ms with marks, {t2 - t1} ms without"
  IO.println s!"{bad} rejected"
  return if bad == 0 then 0 else 1
