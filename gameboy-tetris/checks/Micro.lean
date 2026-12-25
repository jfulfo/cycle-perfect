/-
  Runs aappleby/gbmicrotest ROMs (32 KB) on the full machine.
  Usage: micro ROM...
         micro shift N ROM...   with the PPU N M-cycles later at power-on (one line of output)
  A test leaves its result in FF80, the value measured on a real DMG in FF81,
  and 01 (pass) or FF (fail) in FF82.  Faults are listed, not fatal.
-/
import GBLean.Machine
open GB

partial def runTest (m : Machine) (n : Nat) (fault : UInt32) : Machine × Bool × UInt32 :=
  let v := m.bus.hram.get! 2
  if v == 1 || v == 0xFF then (m, true, fault)
  else if n == 0 then (m, false, fault)
  else
    let m := m.step
    if m.bus.fault != 0 then
      let ft := m.bus.fault
      let s := m.bus
      runTest { m with bus := { s with fault := 0 } } (n - 1) (if fault == 0 then ft else fault)
    else runTest m (n - 1) fault

/-- the PPU moved by a few M-cycles at power-on (it starts at line 153, M-cycle 99) -/
def shifted (m : Machine) (k : Int) : Machine :=
  let c := (99 + k).toNat
  { m with bus := { m.bus with line := if c ≥ 114 then 0 else 153, cyc := (c % 114).toUInt8 } }

def main (args : List String) : IO UInt32 := do
  if let "shift" :: k :: fs := args then
    let mut bad : List String := []
    for f in fs do
      let (m, done, _) := runTest ((shifted (Machine.powerOn (← IO.FS.readBinFile f)) (k.toInt?.getD 0)).latch 0) 1000000 0
      if !(done && m.bus.hram.get! 2 == 1) then bad := ((f.splitOn "/").getLast!.dropEnd 3).toString :: bad
    IO.println s!"PPU {k}: {fs.length - bad.length} of {fs.length} pass; not: {bad.reverse.take 12}"
    return 0
  let mut pass := 0; let mut fail := 0; let mut none := 0
  for f in args do
    let rom ← IO.FS.readBinFile f
    let (m, done, ft) := runTest ((Machine.powerOn rom).latch 0) 1000000 0
    let name := (f.splitOn "/").getLast!.dropEnd 3
    let r := (m.bus.hram.get! 0).toNat; let e := (m.bus.hram.get! 1).toNat
    let note := if ft == 0 then "" else s!"   fault {ft >>> 16} at {ft &&& 0xFFFF}"
    if !done then none := none + 1; IO.println s!"no result  {name}{note}"
    else if m.bus.hram.get! 2 == 1 then pass := pass + 1; IO.println s!"pass  {name}{note}"
    else fail := fail + 1; IO.println s!"FAIL  {name}  got {r}, hardware {e}{note}"
  IO.println s!"{pass} passed, {fail} failed, {none} give no result"
  return 0
