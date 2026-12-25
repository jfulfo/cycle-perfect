/- Speed of the replay from a recorded state.  usage: benchat ROM RECORD MOVIE START FRAMES [def|old]
RECORD: a state as tools/dump.cpp writes it.  Prints a digest of the complete end state. -/
import NesLean
open NES
def ofRec (rom r : ByteArray) : Machine :=
  let g (i : Nat) := r.get! i
  let w (i : Nat) : UInt16 := (g i).toUInt16 ||| ((g (i+1)).toUInt16 <<< 8)
  let x (o n : Nat) := r.extract (35 + o) (35 + o + n)
  { a := g 0, x := g 1, y := g 2, s := g 3, p := g 4, early := g 5, pc := w 25
    bus := { rom := rom, ram := x 0 2048, par := g 6, nmi := g 9, rule := 0, due := 1, vague := 0, fault := 0
             pos := (w 31).toUInt32 ||| ((w 33).toUInt32 <<< 16)
             io := { vram := x 2048 2048, pal := x 4096 32, oam := x 4128 256, odd := g 7, vbl := g 8, ctrl := g 10, mask := g 11
                     oamaddr := g 12, w := g 13, fineX := g 14, mctl := g 15, mchr0 := g 16, mchr1 := g 17, mprg := g 18, msh := g 19
                     mcnt := g 20, strobe := g 21, sh1 := g 22, sh2 := g 23, pad := g 24, t := w 27, v := 0, vok := 0 } } }
def fnv (h : UInt64) (b : ByteArray) : UInt64 := b.foldl (fun h x => (h ^^^ x.toUInt64) * 0x100000001b3) h
def digest (m : Machine) : UInt64 :=
  let s := m.bus; let i := s.io
  let h := fnv 0xcbf29ce484222325 ⟨#[m.a, m.x, m.y, m.s, m.p, m.early, s.par, s.nmi, s.due, s.vague, s.fault, i.odd, i.vbl, i.ctrl, i.mask, i.oamaddr, i.w,
    i.fineX, i.vok, i.mctl, i.mchr0, i.mchr1, i.mprg, i.msh, i.mcnt, i.strobe, i.sh1, i.sh2, i.pad]⟩
  let h := [m.pc.toUInt64, s.pos.toUInt64, i.t.toUInt64, i.v.toUInt64].foldl (fun h x => (h ^^^ x) * 0x100000001b3) h
  fnv (fnv (fnv (fnv h s.ram) i.vram) i.pal) i.oam
def main (args : List String) : IO UInt32 := do
  let rom := (← IO.FS.readBinFile args[0]!).extract 16 (16 + 32768)
  let m := ofRec rom (← IO.FS.readBinFile args[1]!)
  let mv := (← IO.FS.readBinFile args[2]!)
  let n := args[4]!.toNat!; let o := args[3]!.toNat!
  let is := (mv.extract o (o + n)).toList
  let t0 ← IO.monoMsNow
  let r := match args[5]? with
    | some "def" => nes.frames okPlay rows frameFuel is m 0
    | some _ => framesF okPlay rows frameFuel is m 0
    | none => Flat.framesQ okPlayR rowsR okPlay rows frameFuel is m 0
  match r with
  | none => IO.println "rejected"; return 1
  | some (m, h) => IO.println s!"{is.length} frames, digest {digest m}, rows {h}, level {m.bus.ram.get! 0x64}, {(← IO.monoMsNow) - t0} ms"; return 0
