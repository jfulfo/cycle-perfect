/- Speed of the certified run without comparing.  usage: bench ROM MOVIE FRAMES; prints a digest of the end state -/
import NesLean
open NES
def main (args : List String) : IO UInt32 := do
  let rom := (← IO.FS.readBinFile args[0]!).extract 16 (16 + 32768)
  let h ← IO.FS.Handle.mk args[1]! .read
  let n := args[2]!.toNat!
  let mv ← h.read n.toUSize
  let t0 ← IO.monoMsNow
  let m := Machine.powerOn rom ⟨Array.replicate 2048 0⟩ 0 1
  match framesF (fun m => m.bus.fault == 0) (fun _ => 0) 100000 mv.toList m 0 with
  | none => IO.println "fault"; return 1
  | some (m, _) =>
    let d := m.bus.ram.foldl (fun h x => (h ^^^ x.toUInt64) * 0x100000001b3) (0xcbf29ce484222325 ^^^ m.bus.pos.toUInt64)
    IO.println s!"{mv.size} frames, digest {d}, {(← IO.monoMsNow) - t0} ms"
    return 0
