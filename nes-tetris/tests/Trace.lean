/-
  One line per NMI, straight from the definition (`Machine.step`, not the fast runner):
  number, CPU cycle, interrupted address, stack pointer, hash of all RAM.
  The same lines are written by the script for Mesen 2 (in the source project), so this compares the MODEL with an
  emulator by other people.  usage: trace ROM MOVIE FRAMES FILL ALIGN RULE OUT
  The model has no absolute clock.  The cycle is counted here from the picture position: the first instruction starts
  after 8 cycles, and a picture has 89,342 dots, or one less when the odd-picture skip happens.
-/
import NesLean
open NES

def hex (n w : Nat) : String := let s := (Nat.toDigits 16 n).asString.toUpper; ("".pushn '0' (w - s.length)) ++ s

def ramHash (r : ByteArray) : UInt32 := Id.run do
  let mut h : UInt32 := 0
  for j in [0:512] do
    let g (k : Nat) : UInt32 := (r.get! (4 * j + k)).toUInt32
    let w : UInt32 := g 0 ||| (g 1 <<< 8) ||| (g 2 <<< 16) ||| (g 3 <<< 24)
    h := h * (31 : UInt32) + w
  return h

def main (a : List String) : IO UInt32 := do
  let rom := (← IO.FS.readBinFile a[0]!).extract 16 (16 + 32768)
  let inp ← IO.FS.readBinFile a[1]!
  let num (i : Nat) := (a[i]!).toNat!
  let mut m := Machine.powerOn rom ⟨Array.replicate 2048 (num 3).toUInt8⟩ (num 5).toUInt8 (num 4).toUInt8
  let out ← IO.FS.Handle.mk a[6]! .write
  let mut dots : UInt64 := 24
  let mut nmis := 0
  for k in [0:num 2] do
    m := Machine.latch m (inp.get! k)
    repeat
      let pos := m.bus.pos
      let pc := m.pc
      let sp := m.s
      m := Machine.step m
      let q := m.bus.pos
      let d := if q ≥ pos then q - pos else if (q + 89342 - pos) % 3 == 0 then q + 89342 - pos else q + 89341 - pos
      dots := dots + d.toUInt64
      -- only an interrupt pushes three bytes and arrives at the NMI handler
      if m.s == sp - 3 && m.pc == Core.mk16 (rom.get! 0x7FFB) (rom.get! 0x7FFA) then
        nmis := nmis + 1
        out.putStrLn s!"{nmis} {dots / 3 - 1} {hex pc.toNat 4} {hex m.s.toNat 2} {hex (ramHash m.bus.ram).toNat 8}"
      if Machine.due m || m.bus.fault != 0 then break
    if m.bus.fault != 0 then
      IO.println s!"FAULT {m.bus.fault} in frame {k}"; return 1
  out.flush
  IO.println s!"{num 2} frames, {nmis} interrupts, {dots / 3} cycles"
  return 0
