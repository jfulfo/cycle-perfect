/-
  Which hardware does a movie actually exercise?  The CPU core is generic, so
  the same `Core.step` runs here on the real machine wrapped in a recorder.

  usage: usage ROM MOVIE [FIRSTFRAMES]
  usage: usage phase ROM MOVIE [SHIFT...]   does the movie still work if the assumed PPU position
         (SHIFT = 3) or divider (SHIFT = div3) at power-on is off by a few M-cycles?
-/
import GBLean
open GB

structure Rec where
  sys : Sys
  /-- reads and writes of FF00-FFFF except high RAM -/
  rd  : Array Nat
  wr  : Array Nat
  /-- named events -/
  ev  : Array Nat

def evNames : Array String := #[
  "LY read on line 153", "LY read in M-cycle 0 of a line", "STAT read between M-cycles 64 and 94 of a line",
  "VRAM read while closed", "VRAM write while closed (lost)", "OAM read by CPU", "OAM write by CPU",
  "VRAM write on a visible line, accepted", "CPU access outside FE00-FFFF during OAM DMA",
  "lines whose mode 3 length is unknown", "interrupt raised by TIMA", "HALT M-cycles"]

@[inline] def bump (a : Array Nat) (i : Nat) : Array Nat := a.modify i (· + 1)

instance : Bus Rec where
  tick r :=
    let was := r.sys.m3u
    let s := r.sys.tick
    let ev := if s.m3u && !was then bump r.ev 9 else r.ev
    { r with sys := s, ev := if s.timSt == 2 && s.tac &&& 4 != 0 then bump ev 10 else ev }
  peek r a := r.sys.peek a
  readFx r a := Id.run do
    let s := r.sys
    let mut ev := r.ev
    if a == 0xFF44 && s.lcdOn then
      if s.line == 153 then ev := bump ev 0
      if s.cyc == 0 then ev := bump ev 1
    if a == 0xFF41 && s.lcdOn && s.line < 144 && s.cyc ≥ 64 && s.cyc < 95 then ev := bump ev 2
    if a ≥ 0x8000 && a < 0xA000 && !s.vramR then ev := bump ev 3
    if a ≥ 0xFE00 && a < 0xFEA0 then ev := bump ev 5
    if s.dmaOn && a < 0xFE00 then ev := bump ev 8
    let rd := if a ≥ 0xFF00 && (a < 0xFF80 || a == 0xFFFF) then bump r.rd (a - 0xFF00).toNat else r.rd
    return { sys := s.readFx a, rd := rd, wr := r.wr, ev := ev }
  poke r a v := Id.run do
    let s := r.sys
    let mut ev := r.ev
    if a ≥ 0x8000 && a < 0xA000 then
      if !s.vramW then ev := bump ev 4
      else if s.lcdOn && s.line < 144 then ev := bump ev 7
    if a ≥ 0xFE00 && a < 0xFEA0 then ev := bump ev 6
    if s.dmaOn && a < 0xFE00 then ev := bump ev 8
    let wr := if a ≥ 0xFF00 && (a < 0xFF80 || a == 0xFFFF) then bump r.wr (a - 0xFF00).toNat else r.wr
    return { sys := s.poke a v, rd := r.rd, wr := wr, ev := ev }
  idu r w := { r with sys := r.sys.idu w }
  ie r := r.sys.ier
  iflag r := r.sys.iflag
  hflag r := r.sys.hflag
  ack r m := { r with sys := r.sys.ack m }
  illegal r op := { r with sys := Bus.illegal r.sys op }

def recStep (c : Core Rec) : Core Rec := c.step

partial def runR (c : Core Rec) : Core Rec :=
  if c.bus.sys.clk ≥ frameLen then c
  else runR (recStep (if c.halt == 1 then c.onBus fun r => { r with ev := bump r.ev 11 } else c))

def hx (n : Nat) : String := String.ofList (Nat.toDigits 16 n) |>.toUpper

def ofMachine (m : Machine) : Core Rec :=
  let z := Array.replicate 256 0
  { a := m.a, f := m.f, b := m.b, c := m.c, d := m.d, e := m.e, h := m.h, l := m.l, ime := m.ime,
    halt := m.halt, sp := m.sp, pc := m.pc, bus := ⟨m.bus, z, z, Array.replicate 12 0⟩ }

def main (args : List String) : IO UInt32 := do
  match args with
  | "phase" :: romf :: movf :: shifts =>
    let rom ← IO.FS.readBinFile romf
    let mv ← IO.ofExcept ((Movie.parse rom (← IO.FS.readBinFile movf)).mapError IO.userError)
    let todo := if shifts.isEmpty then ["-1", "0", "1", "2", "3", "4", "5", "6", "div-1", "div1", "div2"] else shifts
    for t in todo do
      let isDiv := t.startsWith "div"
      let shift : Int := ((if isDiv then (t.drop 3).toString else t).toInt?).getD 0
      let name := s!"{if isDiv then "divider" else "PPU"} {shift} M-cycles"
      -- the documented values are line 153, cyc 99 and ABCC for the divider
      let m := Machine.powerOn rom
      let c := (99 + shift).toNat
      let m := { m with bus := if isDiv then { m.bus with div := (0x1ABC8 + 4 * shift).toNat.toUInt16 } else { m.bus with
        line := if c ≥ 114 then 0 else 153
        cyc := (c % 114).toUInt8 } }
      -- the opening, frame by frame, stopping when the game is lost (state 01 or 0D once play has begun)
      let mut S := m; let mut i := 0; let mut lost := false; let mut fault := false
      for b in mv.pre do
        if !lost && !fault then
          match gameBoy.frames noFault (fun _ => 0) frameFuel [b] S 0 with
          | none => fault := true
          | some (S', _) =>
            S := S'; i := i + 1
            let v := S.ram 0xFFE1
            if i > 600 && (v == 1 || v == 0x0D) then lost := true
      if fault then IO.println s!"{name}: fault in frame {i}"
      else if lost then IO.println s!"{name}: FAILS, game over at movie frame {i - 1}"
      else
        let ws := tetrisGoal ++ mv.watches
        match runLoop ws mv.loop S with
        | none => IO.println s!"{name}: the loop breaks a watch"
        | some (S', h) =>
          IO.println s!"{name}: loop closes = {decide (S' = S)}, every watch holds = {allHit ws h}"
      (← IO.getStdout).flush
    return 0
  | romf :: movf :: rest =>
    let rom ← IO.FS.readBinFile romf
    let mv ← IO.ofExcept ((Movie.parse rom (← IO.FS.readBinFile movf)).mapError IO.userError)
    let n := (rest.head? >>= String.toNat?).getD 100000000
    let mut c := ofMachine (Machine.powerOn rom)
    let mut k := 0
    for b in (mv.pre ++ mv.loop).take n do
      c := runR (c.onBus fun r => { r with sys := r.sys.latch b })
      k := k + 1
    IO.println s!"{k} frames"
    for i in [0:256] do
      let r := c.bus.rd[i]!; let w := c.bus.wr[i]!
      if r + w > 0 then IO.println s!"  FF{if i < 16 then "0" else ""}{hx i}  reads {r}  writes {w}"
    for i in [0:evNames.size] do IO.println s!"  {evNames[i]!}: {c.bus.ev[i]!}"
    IO.println s!"  fault code: {c.bus.sys.fault >>> 16}"
    return 0
  | _ => IO.println "usage: usage [phase] ROM MOVIE"; return 2
