/-
  Compares the model with our C++ emulator (emulator/): the COMPLETE state after every
  frame.  The emulator's states come from standard input (tools/dump.cpp in the source project).
  usage: dump ROM MOVIE FRAMES FILL ALIGN RULE [PAR VBL] | lockstep ROM FILL ALIGN(0..2) RULE [FAULT PAR VBL]
  FAULT = a number: a control.  One thing in the model's state is changed once at frame 1000; must be caught.
-/
import NesLean
open NES

def le (b : ByteArray) (v : UInt32) (n : Nat) : ByteArray := (List.range n).foldl (fun b k => b.push (v >>> (8 * k.toUInt32)).toUInt8) b

/-- all of the state except the ROM; the order is the one of tools/dump.cpp -/
def Machine.bytes (m : Machine) : ByteArray :=
  let b := m.bus
  let s := m.bus.io
  let b := ByteArray.mk #[m.a, m.x, m.y, m.s, m.p, m.early, b.par, s.odd, s.vbl, b.nmi, s.ctrl, s.mask, s.oamaddr, s.w, s.fineX,
    s.mctl, s.mchr0, s.mchr1, s.mprg, s.msh, s.mcnt, s.strobe, s.sh1, s.sh2, s.pad]
  let b := le (le (le (le b m.pc.toUInt32 2) s.t.toUInt32 2) s.v.toUInt32 2) m.bus.pos 4
  b ++ m.bus.ram ++ s.vram ++ s.pal ++ s.oam
def recSize : Nat := 25 + 10 + 2048 + 2048 + 32 + 256
def nameOf (i : Nat) : String :=
  let n := ["a","x","y","s","p","early","par","odd","vbl","nmi","ctrl","mask","oamaddr","w","fineX","mctl","mchr0","mchr1","mprg","msh","mcnt","strobe","sh1","sh2","pad","pc","pc","t","t","v","v","pos","pos","pos","pos"]
  if h : i < n.length then n[i] else if i < 35 + 2048 then s!"ram {(Nat.toDigits 16 (i-35)).asString}" else if i < 35 + 4096 then s!"vram {i-35-2048}"
  else if i < 35 + 4096 + 32 then s!"pal {i-35-4096}" else s!"oam {i-35-4128}"

/-- one frame with the function used by the checker (wait loop in jumps); on a fault the run is repeated
step by step to show where it happened -/
partial def frame (m : Machine) (i : UInt8) : Machine :=
  match goF (fun m => m.bus.fault == 0) (fun _ => 0) 100000 (Machine.latch m i) 0 with
  | some (s, _) => s
  | none => slow (Machine.latch m i)
where slow (m : Machine) : Machine := if Machine.due m || m.bus.fault != 0 then m else slow (Machine.step m)

partial def readN (h : IO.FS.Stream) (b : ByteArray) (n : Nat) : IO ByteArray := do
  if b.size ≥ n then return b
  let c ← h.read (n - b.size).toUSize
  if c.isEmpty then return b else readN h (b ++ c) n

def main (args : List String) : IO UInt32 := do
  let rom := (← IO.FS.readBinFile args[0]!).extract 16 (16 + 32768)
  let num (i : Nat) := ((args[i]?).bind String.toNat?).getD 0
  let mut m := Machine.powerOn rom ⟨Array.replicate 2048 (num 1).toUInt8⟩ (num 3).toUInt8 (num 2).toUInt8 (num 5).toUInt8 (num 6).toUInt8
  let fault := num 4
  let inp ← IO.getStdin
  let mut k := 0
  let mut vokFrames := 0
  repeat
    let r ← readN inp (ByteArray.emptyWithCapacity (1 + recSize)) (1 + recSize)
    if r.size != 1 + recSize then break
    if k == 1000 then
      match fault with
      | 1 => m := { m with bus := { m.bus with pos := m.bus.pos + 1 } }
      | 2 => m := { m with bus := { m.bus with par := m.bus.par ^^^ 1 } }
      | 3 => m := { m with bus := { m.bus with ram := m.bus.ram.set! 0x17 (m.bus.ram.get! 0x17 ^^^ 2) } }
      | 4 => m := { m with bus := { m.bus with io := { m.bus.io with odd := m.bus.io.odd ^^^ 1 } } }
      | 5 => m := { m with bus := { m.bus with rom := m.bus.rom.set! 0x2B47 (m.bus.rom.get! 0x2B47 ^^^ 1) } }
      | _ => pure ()
    m := frame m (r.get! 0)
    k := k + 1
    if m.bus.fault != 0 then
      IO.println s!"FAULT {m.bus.fault} in frame {k-1}, pc {(Nat.toDigits 16 m.pc.toNat).asString}"; return 1
    let mine := Machine.bytes m
    let theirs := if m.bus.io.vok == 0 then ((r.extract 1 (1 + recSize)).set! 29 0).set! 30 0 else r.extract 1 (1 + recSize)
    if m.bus.io.vok == 1 then vokFrames := vokFrames + 1
    if mine != theirs then
      let d := (List.range recSize).filter fun i => mine.get! i != theirs.get! i
      IO.println s!"DIFFERENT after frame {k-1}: {d.length} bytes; {(d.take 12).map fun i => s!"{nameOf i} model {mine.get! i} emulator {theirs.get! i}"}"
      return 1
  IO.println s!"{k} frames, complete state equal after each; video address known in {vokFrames}; vague {m.bus.vague}"
  return 0
