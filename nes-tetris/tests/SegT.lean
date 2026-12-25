/- Checks single segments of a packed movie as a program. usage: segt DIR FIRST LAST [old]
Prints, for each, whether the new function accepts it, and with `old` also the end states' equality under `framesF`. -/
import NesLean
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
  for i in [lo : hi + 1] do
    let r := D.seg i
    let mut o := ""
    if args.length > 3 then
      let is := D.inp i
      let e := if i < D.a then framesF okAny (fun _ => 0) frameFuel is (D.st i) 0 else framesF okPlay rows frameFuel is (D.st i) 0
      let S := D.st (i + 1)
      o := match e with
        | none => " old: stops"
        | some (E, _) => s!" old: end state equal {decide (E = S)}, ram {E.bus.ram == S.bus.ram}, pos {E.bus.pos} {S.bus.pos}"
    unless r do bad := bad + 1
    IO.println s!"segment {i}: {r}, {(D.inp i).length} frames{o}"
  IO.println s!"{bad} rejected"
  return if bad == 0 then 0 else 1
