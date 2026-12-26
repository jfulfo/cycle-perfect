import Dragster.Machine.Atari
/-! Compares the Lean machine with records made by Stella (xs.c), read from standard input.
`FMem` and its `Bus` instance are copied from checks/LockstepMain.lean: `Mos.step` and `Atari.select` are the
proof's own definitions; RAM is an array.  usage: xstella ROM JUNK < records -/
open Dragster Dragster.Mos

structure FMem where
  rom : ByteArray
  ram : ByteArray
  io : Nat → Nat

instance : Bus FMem where
  rd m a := match Atari.select a with
    | .rom o => (m.rom.get! o).toNat
    | .ram c => (m.ram.get! c).toNat
    | .chips => m.io a % 256
  wr m a v := match Atari.select a with
    | .ram c => { m with ram := m.ram.set! c (UInt8.ofNat v) }
    | _ => m

structure Vcs where
  cpu : Cpu
  mem : FMem

structure Seen where
  steps : Nat := 0
  fin0 : Nat := 0
  fin1 : Nat := 0
  resets : Nat := 0
  selects : Nat := 0

/-- run at least one instruction, then up to the next visit of `$F29A` -/
partial def toSync (s : Vcs) (seen : Seen) : Except String (Vcs × Seen) :=
  let rec go (s : Vcs) (n : Nat) (seen : Seen) : Except String (Vcs × Seen) :=
    if n > 100000 then .error s!"no VSYNC, pc {s.cpu.pc}" else
    let pc := s.cpu.pc
    let seen := if pc = 0xF39E && !s.cpu.z then (if s.cpu.x = 0 then { seen with fin0 := seen.fin0 + 1 } else { seen with fin1 := seen.fin1 + 1 })
      else if pc = 0xF2E9 then { seen with resets := seen.resets + 1 } else if pc = 0xF2FB then { seen with selects := seen.selects + 1 } else seen
    match step s.cpu s.mem with
    | none => .error s!"undocumented opcode at {s.cpu.pc}"
    | some (t, m) => if t.pc = 0xF29A then .ok (⟨t, m⟩, { seen with steps := seen.steps + n + 1 }) else go ⟨t, m⟩ (n + 1) seen
  go s 0 seen

partial def readN (h : IO.FS.Stream) (n : Nat) (acc : ByteArray := .empty) : IO ByteArray := do
  if acc.size ≥ n then return acc
  let b ← h.read (USize.ofNat (n - acc.size))
  if b.size = 0 then return acc
  readN h n (acc ++ b)

def hex (n : Nat) : String := let d := Nat.toDigits 16 n; String.ofList (if d.length < 2 then '0' :: d else d)

def main (args : List String) : IO UInt32 := do
  let [f, junk] := args | do IO.println "usage"; return 2
  let rom ← IO.FS.readBinFile f
  let junk := junk.toNat! % 256
  let inp ← IO.getStdin
  let init : Vcs := ⟨⟨junk, junk, junk, junk, 0xF000, true, false, false, true, true, false⟩, ⟨rom, ByteArray.mk (Array.replicate 128 (UInt8.ofNat junk)), fun _ => 0⟩⟩
  let mut s := init
  let mut seen : Seen := {}
  let mut first := true
  let mut n := 0; let mut ons := 0; let mut skipped := 0; let mut frame := 0; let mut bad := 0; let mut regbad := 0; let mut game2 := 0
  let mut clocks : Array String := #[]; let mut nclk := 0
  repeat
    let r ← readN inp 141
    if r.size < 141 then break
    let b (i : Nat) : Nat := (r.get! i).toNat
    if b 0 = 1 then
      s := init; ons := ons + 1; frame := 0; first := true
    let pc := b 138 + 256 * b 139
    if pc ≠ 0xF29A then
      -- only the unsynchronised picture right after power-on may end elsewhere
      if !first then IO.println s!"MISALIGNED power-on {ons} frame {frame}: Stella stopped at {hex pc}"; return 1
      skipped := skipped + 1
    else
      first := false
      let (a, sw, p0, p1) := (b 1, b 2, b 3, b 4)
      let io : Nat → Nat := fun x => if x = 0x280 then a else if x = 0x282 then sw else if x = 0x0C then p0 else if x = 0x0D then p1 else 0
      let old := seen
      match toSync { s with mem := { s.mem with io := io } } seen with
      | .error e => IO.println s!"LEAN MODEL STOPS: {e}; power-on {ons} frame {frame}"; return 1
      | .ok (s', sn) =>
        s := s'; seen := sn; n := n + 1
        if s.mem.ram.get! 0 ≠ 0 then game2 := game2 + 1
        let diff := (List.range 128).filter fun i => s.mem.ram.get! i ≠ r.get! (5 + i)
        let c := s.cpu
        let regs := [c.a, c.x, c.y, c.sp, (if c.n then 128 else 0) + (if c.v then 64 else 0) + (if c.d then 8 else 0) + (if c.i then 4 else 0) + (if c.z then 2 else 0) + (if c.c then 1 else 0)]
        let sregs := (List.range 5).map fun i => b (133 + i)
        if regs ≠ sregs then
          if regbad = 0 then IO.println s!"FIRST REGISTER DIFFERENCE power-on {ons} frame {frame}: A X Y SP P Lean {regs.map hex} Stella {sregs.map hex}"
          regbad := regbad + 1
        if sn.fin0 ≠ old.fin0 || sn.fin1 ≠ old.fin1 then
          let p := if sn.fin0 ≠ old.fin0 then 0 else 1
          let l := [0x33, 0x35, 0x37].map fun k => hex (s.mem.ram.get! (k + p)).toNat
          let t := [0x33, 0x35, 0x37].map fun k => hex (b (5 + k + p))
          nclk := nclk + 1
          if clocks.size < 5 then clocks := clocks.push s!"P{p} Lean {l} Stella {t}"
        if !diff.isEmpty then
          if bad = 0 then
            IO.println s!"FIRST RAM DIFFERENCE power-on {ons} frame {frame}, inputs SWCHA {hex a} SWCHB {hex sw} INPT4 {hex p0} INPT5 {hex p1}"
            for i in diff do IO.println s!"  cell {hex (i + 128)}: Lean {hex (s.mem.ram.get! i).toNat} Stella {hex (b (5 + i))}"
          bad := bad + 1
    frame := frame + 1
  IO.println s!"power-ons {ons} (junk {hex junk}), frames compared {n}, instructions {seen.steps}, frames with a RAM difference {bad}, with a register difference {regbad}; Resets {seen.resets}, Selects {seen.selects}, finishes P0 {seen.fin0} P1 {seen.fin1}, frames in game 2 {game2}, unsynchronised first pictures skipped {skipped}; finish clocks e.g. {clocks.toList}"
  return (if bad = 0 && regbad = 0 then 0 else 1)
