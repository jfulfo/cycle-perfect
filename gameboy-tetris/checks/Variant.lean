/-
  Does a doubtful detail of the PPU matter to a movie?  Run the real machine and
  a variant that differs only in that detail, and compare the states.
  usage: variant ly153|mode3 ROM MOVIE FRAMES
    ly153: LY reads 153 for the whole of line 153 instead of one M-cycle
    mode3: STAT and VRAM see mode 3 end one M-cycle later on every line
-/
import GBLean
open GB

structure Alt where
  sys : Sys
  kind : Bool   -- true: ly153, false: mode3

@[inline] def later (s : Sys) (k : Bool) : Sys :=
  if !k && s.cyc ≥ 64 && s.cyc == s.m3v && s.line < 144 then { s with m3v := s.m3v + 1 } else s

instance : Bus Alt where
  tick r := { r with sys := r.sys.tick }
  peek r a :=
    if r.kind then (if a == 0xFF44 && r.sys.line == 153 then 153 else r.sys.peek a)
    else (later r.sys r.kind).peek a
  readFx r a := { r with sys := r.sys.readFx a }
  poke r a v :=
    if !r.kind && a ≥ 0x8000 && a < 0xA000 && !(later r.sys r.kind).vramW then r
    else { r with sys := r.sys.poke a v }
  idu r w := { r with sys := r.sys.idu w }
  ie r := r.sys.ier
  iflag r := r.sys.iflag
  hflag r := r.sys.hflag
  ack r m := { r with sys := r.sys.ack m }
  illegal r op := { r with sys := Bus.illegal r.sys op }

partial def runA (c : Core Alt) : Core Alt := if c.bus.sys.clk ≥ frameLen then c else runA c.step
partial def runM (c : Machine) : Machine := if c.due then c else runM c.step

def wrap (m : Machine) (k : Bool) : Core Alt :=
  { a := m.a, f := m.f, b := m.b, c := m.c, d := m.d, e := m.e, h := m.h, l := m.l, ime := m.ime,
    halt := m.halt, sp := m.sp, pc := m.pc, bus := ⟨m.bus, k⟩ }

def back (c : Core Alt) : Machine :=
  { a := c.a, f := c.f, b := c.b, c := c.c, d := c.d, e := c.e, h := c.h, l := c.l, ime := c.ime,
    halt := c.halt, sp := c.sp, pc := c.pc, bus := c.bus.sys }

/-- run to the next joypad byte, checking faults and watches at every instruction as
the checker does; returns the REACH watches seen and whether all is well -/
partial def runW (ws : List Watch) (c : Core Alt) (h : Nat) : Core Alt × Nat × Bool :=
  let view : Machine := back c
  if !okLoop ws view then (c, h, false)
  else if c.bus.sys.clk ≥ frameLen then (c, h ||| hitMask ws view, true)
  else runW ws c.step (h ||| hitMask ws view)

def main (args : List String) : IO UInt32 := do
  let [kind, romf, movf, n] := args | IO.println "usage: variant ly153|mode3 ROM MOVIE FRAMES"; return 2
  let rom ← IO.FS.readBinFile romf
  let mv ← IO.ofExcept ((Movie.parse rom (← IO.FS.readBinFile movf)).mapError IO.userError)
  let mut m := Machine.powerOn rom
  let mut c := wrap m (kind == "ly153")
  let mut atP := c
  let mut i := 0; let mut same := 0; let mut first := 0
  for b in (mv.pre ++ mv.loop).take (n.toNat?.getD 0) do
    if i == mv.pre.length then atP := c
    m := runM (m.latch b)
    c := runA (c.onBus fun r => { r with sys := r.sys.latch b })
    i := i + 1
    if i % 50000 == 0 then
      IO.println s!"  ... {i} frames, {same} equal so far"
      (← IO.getStdout).flush
    if decide (back c = m) then same := same + 1 else if first == 0 then first := i
  let ram (m : Machine) (a : UInt16) := m.ram a
  IO.println s!"{kind}: {i} frames, states equal after {same} of them, first difference after frame {first}; equal at the end: {decide (back c = m)}"
  IO.println s!"  score bytes {ram m 0xC0A2} {ram m 0xC0A1} {ram m 0xC0A0} / {ram (back c) 0xC0A2} {ram (back c) 0xC0A1} {ram (back c) 0xC0A0}; state byte {ram m 0xFFE1} / {ram (back c) 0xFFE1}"
  IO.println s!"  first fault on the variant machine: code {c.bus.sys.fault >>> 16}"
  if i == mv.pre.length + mv.loop.length then
    let d := decide (back c = back atP)
    IO.println s!"  the loop closes on the variant machine too: {d}"
    -- one more lap with everything the checker looks at
    let ws := tetrisGoal ++ mv.watches
    let mut w := atP; let mut h := 0; let mut ok := true
    for b in mv.loop do
      if ok then
        let (w', h', ok') := runW ws (w.onBus fun r => { r with sys := r.sys.latch b }) h
        w := w'; h := h'; ok := ok'
    IO.println s!"  no fault and every ALWAYS watch holds at every instruction of the loop: {ok}; every REACH watch reached: {allHit ws h}; closes: {decide (back w = back atP)}"
  return 0
