/-
  Runs mooneye test ROMs (32 KB) on the full machine.
  Usage: mooneye ROM...
  A test ends at the magic opcode `LD B,B`; it passed iff B,C,D,E,H,L are then
  3,5,8,13,21,34.  Faults are listed, not fatal: these tests deliberately poke
  at things the checker refuses.
-/
import GBLean.Machine
open GB

/-- run until the magic breakpoint or `n` instructions -/
partial def runTest (m : Machine) (n : Nat) (faults : List (UInt32 × UInt32)) :
    Machine × Bool × List (UInt32 × UInt32) :=
  if n == 0 then (m, false, faults)
  else if m.halt == 0 && m.bus.peek m.pc == 0x40 then (m, true, faults)
  else
    let m := m.step
    let ft := m.bus.fault
    if ft != 0 then
      let p := (ft >>> 16, ft &&& 0xFFFF)
      let faults := if faults.any (·.1 == p.1) then faults else p :: faults
      let s := m.bus
      runTest { m with bus := { s with fault := 0 } } (n - 1) faults
    else runTest m (n - 1) faults

def main (args : List String) : IO UInt32 := do
  let mut pass := 0; let mut fail := 0
  for f in args do
    let rom ← IO.FS.readBinFile f
    let (m, done, faults) := runTest ((Machine.powerOn rom).latch 0) 20000000 []
    let ok := done && m.b == 3 && m.c == 5 && m.d == 8 && m.e == 13 && m.h == 21 && m.l == 34
    if ok then pass := pass + 1 else fail := fail + 1
    let name := (f.splitOn "mooneye-build/").getLast!
    let verdict := if ok then "pass" else if done then "FAIL" else "FAIL (no result)"
    let note := if faults.isEmpty then "" else
      "   faults: " ++ ", ".intercalate (faults.reverse.map fun (c, a) => s!"code {c} at {a}")
    IO.println s!"{verdict}  {name}{note}"
    if !ok then
      -- tests that check registers leave the saved and expected values in HRAM
      IO.println s!"      screen: {(List.range 18).filterMap fun r =>
        let row := (List.range 20).map fun c => Char.ofNat (m.bus.vram.get! (0x1800 + 32 * r + c)).toNat
        let t := (String.ofList row).trimAscii.toString.replace "\x00" ""
        if t.isEmpty then none else some t}"
  IO.println s!"{pass} passed, {fail} failed"
  return 0
