/-
  gbcheck: command line front end.

    gbcheck verify ROM MOVIE [FILL]   run the certified checker `GB.check`
    gbcheck tetris ROM MOVIE [FILL]   the same with `GB.checkTetris` (see GBLean/Tetris.lean)
    gbcheck explain ROM MOVIE [FILL]  step through a movie and say where and why it fails
    gbcheck hash ROM MOVIE EVERY      print a state digest every EVERY frames
    gbcheck bench ROM FRAMES          measure speed with no buttons pressed
    gbcheck screen ROM MOVIE FRAMES   tile map and high RAM after so many frames
    gbcheck watch ROM MOVIE ADDR      print the changes of one RAM byte
    gbcheck faults ROM MOVIE          list unmodelled events, continuing past them

  Only `verify` and `tetris` matter for the theorems: they evaluate `GB.check` and
  `GB.checkTetris`, the functions that `GB.check_sound` and `GB.tetris_forever`
  are about.  Everything else is diagnostics.
-/
import GBLean
import GBLean.Sha1
open GB

/-- one frame, unchecked -/
partial def runTo (m : Machine) : Machine := if m.due then m else runTo m.step
def frame (m : Machine) (b : UInt8) : Machine := runTo (m.latch b)

/-- everything in the state except ROM and RAM arrays, with names -/
def scalars (m : Machine) : List (String × Nat) :=
  let s := m.bus
  [("A", m.a.toNat), ("F", m.f.toNat), ("B", m.b.toNat), ("C", m.c.toNat), ("D", m.d.toNat),
   ("E", m.e.toNat), ("H", m.h.toNat), ("L", m.l.toNat), ("SP", m.sp.toNat), ("PC", m.pc.toNat),
   ("IME", m.ime.toNat), ("HALT", m.halt.toNat), ("fault", s.fault.toNat), ("undefN", s.undefN.toNat), ("clk", s.clk.toNat),
   ("divider", s.div.toNat), ("buttons", s.joy.toNat), ("P1", s.p1.toNat), ("SB", s.sb.toNat),
   ("SC", s.sc.toNat), ("serN", s.serN.toNat), ("TIMA", s.tima.toNat), ("TMA", s.tma.toNat),
   ("TAC", s.tac.toNat), ("timSt", s.timSt.toNat), ("IF", s.ifl.toNat), ("IE", s.ier.toNat),
   ("LCDC", s.lcdc.toNat), ("STAT", s.stat.toNat), ("SCY", s.scy.toNat), ("SCX", s.scx.toNat),
   ("LYC", s.lyc.toNat), ("BGP", s.bgp.toNat), ("OBP0", s.obp0.toNat), ("OBP1", s.obp1.toNat),
   ("WY", s.wy.toNat), ("WX", s.wx.toNat), ("line", s.line.toNat), ("cyc", s.cyc.toNat),
   ("m3i", s.m3i.toNat), ("m3v", s.m3v.toNat), ("m3u", s.m3u.toNat), ("first", s.first.toNat),
   ("statLine", s.statLine.toNat), ("lyEq", s.lyEq.toNat), ("DMA", s.dma.toNat),
   ("dmaPend", s.dmaPend.toNat), ("dmaSrc", s.dmaSrc.toNat), ("dmaPos", s.dmaPos.toNat)]

def hex (w : Nat) (n : Nat) : String :=
  String.ofList ((List.range w).map fun i => (Nat.digitChar ((n >>> (4 * (w - 1 - i))) % 16)).toUpper)

/-- list the differences between two states -/
def diffs (x y : Machine) : List String :=
  let sc := ((scalars x).zip (scalars y)).filterMap fun (p, q) =>
    if p.2 == q.2 then none else some s!"{p.1}: {hex 4 p.2} -> {hex 4 q.2}"
  let mem (base : Nat) (a b : ByteArray) := (List.range a.size).filterMap fun i =>
    if a.get! i == b.get! i then none
    else some s!"[{hex 4 (base + i)}]: {hex 2 (a.get! i).toNat} -> {hex 2 (b.get! i).toNat}"
  sc ++ mem 0x8000 x.bus.vram y.bus.vram ++ mem 0xC000 x.bus.wram y.bus.wram ++
    mem 0xFE00 x.bus.oam y.bus.oam ++ mem 0xFF80 x.bus.hram y.bus.hram

def faultName (f : UInt32) : String :=
  let n := match (f >>> 16).toNat with
    | 1 => "undefined opcode or STOP" | 2 => "read of an unmapped address"
    | 3 => "read of an audio register" | 4 => "bus conflict with OAM DMA"
    | 5 => "OAM corruption bug" | 6 => "depends on an unknown mode 3 length"
    | 8 => "opposite directions pressed" | 9 => "LCD switched off outside vblank"
    | 10 => "serial transfer on the internal clock" | 11 => "interrupt acknowledge race"
    | 12 => "read of RAM never written since power-on" | _ => "?"
  s!"{n} ({hex 4 (f &&& 0xFFFF).toNat})"

def load (romf movf : String) : IO (ByteArray × Movie) := do
  let rom ← IO.FS.readBinFile romf
  let mv ← IO.ofExcept ((Movie.parse rom (← IO.FS.readBinFile movf)).mapError IO.userError)
  IO.println s!"ROM   {romf}: {rom.size} bytes, SHA-1 {sha1 rom}"
  IO.println s!"movie {movf}: {mv.pre.length} prefix frames, {mv.loop.length} loop frames, {mv.watches.length} watches"
  for w in mv.watches do
    let vals := (List.range 256).filter fun v => w.has v.toUInt8
    let vs := if vals.length ≤ 16 then toString (vals.map (hex 2 ·)) else s!"{vals.length} values"
    IO.println s!"  {if w.reach then "REACH " else "ALWAYS"} [{hex 4 w.adr.toNat}] in {vs}"
  return (rom, mv)

def explain (rom : ByteArray) (fill : UInt8) (mv : Movie) : IO Unit := do
  let mut m := Machine.powerOn rom fill
  let mut i := 0
  for b in mv.pre do
    m := frame m b
    if m.bus.fault != 0 then
      IO.println s!"prefix frame {i}: {faultName m.bus.fault}, PC now {hex 4 m.pc.toNat}"; return
    i := i + 1
  let S := m
  let mut hits := 0
  for b in mv.loop do
    m := m.latch b
    repeat
      if !okLoop mv.watches m then
        if m.bus.fault != 0 then
          IO.println s!"frame {i}: {faultName m.bus.fault}, PC now {hex 4 m.pc.toNat}"
        for w in mv.watches do
          if !w.reach && !w.holds m then
            IO.println s!"frame {i}: ALWAYS watch broken, [{hex 4 w.adr.toNat}] = {hex 2 (m.ram w.adr).toNat}, PC {hex 4 m.pc.toNat}"
        return
      hits := hits ||| hitMask mv.watches m
      if m.due then break
      m := m.step
    i := i + 1
  let d := diffs S m
  if d.isEmpty then IO.println "the loop returns to exactly the same state"
  else
    IO.println s!"the loop does NOT return to the same state; {d.length} differences:"
    for x in d.take 40 do IO.println s!"  {x}"
  for (w, j) in mv.watches.zip (List.range mv.watches.length) do
    if w.reach && !hits.testBit j then IO.println s!"REACH watch [{hex 4 w.adr.toNat}] was never satisfied"

def digest (m : Machine) : UInt64 :=
  let h := (scalars m).foldl (fun h p => (h ^^^ p.2.toUInt64) * 0x100000001b3) 0xcbf29ce484222325
  let add (h : UInt64) (b : ByteArray) := b.foldl (fun h x => (h ^^^ x.toUInt64) * 0x100000001b3) h
  add (add (add (add h m.bus.vram) m.bus.wram) m.bus.oam) m.bus.hram

def fillArg (l : List String) : UInt8 := ((l.head? >>= String.toNat?).getD 0).toUInt8

def main (args : List String) : IO UInt32 := do
  match args with
  | "verify" :: romf :: movf :: rest =>
    let (rom, mv) ← load romf movf
    let fill := fillArg rest
    let t0 ← IO.monoMsNow
    let ok := check rom fill mv
    if ok then
      let ms := max 1 ((← IO.monoMsNow) - t0)
      let n := mv.pre.length + mv.loop.length
      IO.println s!"ACCEPTED (initial RAM fill {fill}): {n} frames in {ms} ms, {n * 1000 / ms} frames/s"
      IO.println "By GB.check_sound this ROM plays for ever under this movie."
      return 0
    else
      IO.println "REJECTED"
      explain rom fill mv
      return 1
  | "tetris" :: romf :: movf :: rest =>
    let (rom, mv) ← load romf movf
    let fill := fillArg rest
    IO.println "plus the built-in Tetris goal: always FFE1=0 (piece in play), always FFAB=0 (not paused), FF9C=6 (rows completed) in every lap"
    let t0 ← IO.monoMsNow
    let ok := checkTetris rom fill mv
    if ok then
      let ms := max 1 ((← IO.monoMsNow) - t0)
      let n := mv.pre.length + mv.loop.length
      IO.println s!"ACCEPTED (initial RAM fill {fill}): {n} frames in {ms} ms, {n * 1000 / ms} frames/s"
      IO.println "By GB.tetris_forever, Tetris is played for ever under this movie."
      return 0
    else
      IO.println "REJECTED"
      explain rom fill { mv with watches := tetrisGoal ++ mv.watches }
      return 1
  | "explain" :: romf :: movf :: rest =>
    let (rom, mv) ← load romf movf
    explain rom (fillArg rest) mv
    return 0
  | ["hash", romf, movf, every] =>
    let (rom, mv) ← load romf movf
    let mut m := Machine.powerOn rom
    let mut i := 0
    let k := max 1 (every.toNat?.getD 1)
    for b in mv.pre ++ mv.loop do
      if i % k == 0 then IO.println s!"{i} {hex 16 (digest m).toNat}"
      m := frame m b
      i := i + 1
    IO.println s!"{i} {hex 16 (digest m).toNat}"
    return 0
  | ["bench", romf, n] =>
    let rom ← IO.FS.readBinFile romf
    let n := n.toNat?.getD 1000
    let loop := List.replicate n (0 : UInt8)
    let t0 ← IO.monoMsNow
    match runPre rom 0 loop with
    | some (m, _) =>
      IO.println s!"pc={hex 4 m.pc.toNat}"
      let ms := max 1 ((← IO.monoMsNow) - t0)
      IO.println s!"{n} frames in {ms} ms: {n * 1000 / ms} frames/s"
    | none => IO.println "fault during the run"
    return 0
  | ["screen", romf, movf, at'] =>
    -- background map (first 20x18 tiles, hex) and some high RAM after a number of frames
    let (rom, mv) ← load romf movf
    let mut m := Machine.powerOn rom
    for b in (mv.pre ++ mv.loop).take (at'.toNat?.getD 0) do m := frame m b
    for r in [0:18] do
      IO.println (" ".intercalate ((List.range 20).map fun c => hex 2 (m.bus.vram.get! (0x1800 + 32 * r + c)).toNat))
    for r in [0:8] do
      IO.println (s!"FF{hex 2 (0x80 + 16 * r)}: " ++ " ".intercalate ((List.range 16).map fun c => hex 2 (m.bus.hram.get! (16 * r + c)).toNat))
    IO.println s!"LCDC={hex 2 m.bus.lcdc.toNat} STAT enables={hex 2 m.bus.stat.toNat} IE={hex 2 m.bus.ier.toNat} fault={faultName m.bus.fault}"
    return 0
  | ["watch", romf, movf, adr] =>
    -- print every change of one RAM byte (hex address), sampled at the end of each frame
    let (rom, mv) ← load romf movf
    let a := adr.toList.foldl (fun n c => 16 * n + (if c.isDigit then c.toNat - 48 else c.toUpper.toNat - 55)) 0
    let mut m := Machine.powerOn rom
    let mut i := 0
    let mut old := m.ram a.toUInt16
    for b in mv.pre ++ mv.loop do
      m := frame m b
      let v := m.ram a.toUInt16
      if v != old then IO.println s!"frame {i}: {hex 2 old.toNat} -> {hex 2 v.toNat}"
      old := v
      i := i + 1
    return 0
  | ["faults", romf, movf] =>
    let (rom, mv) ← load romf movf
    let mut m := Machine.powerOn rom
    let mut i := 0
    let mut n := 0
    for b in mv.pre ++ mv.loop do
      m := m.latch b
      repeat
        if m.due then break
        let pc := m.pc
        m := m.step
        if m.bus.fault != 0 then
          n := n + 1
          if n ≤ 50 then IO.println s!"frame {i} PC {hex 4 pc.toNat} line {m.bus.line} cyc {m.bus.cyc}: {faultName m.bus.fault}"
          m := { m with bus := { m.bus with fault := 0 } }
      i := i + 1
    IO.println s!"{n} faults in {i} frames; {m.bus.undefN} RAM bytes never written"
    return 0
  | _ =>
    IO.println "usage: gbcheck verify|tetris|explain|faults ROM MOVIE [FILL] | hash ROM MOVIE EVERY | bench ROM FRAMES"
    return 2
