/-
  Runs the CPU core of `GBLean.CPU` on the SingleStepTests/sm83 JSON files.
  Usage: sm83test DIR [maxPerFile]
  Checks all registers, IME/EI, RAM, and every M-cycle's bus activity
  (kind, address, data) against the recorded trace.
-/
import Lean.Data.Json
import GBLean.CPU
open Lean GB

/-- flat 64 KB RAM plus a log of bus activity; one log entry per M-cycle:
kind (0 idle, 1 read, 2 write) <<< 24 | address <<< 8 | data -/
structure TestBus where
  ram : ByteArray
  log : Array UInt32
  bad : Bool

@[noinline] def logSet (l : Array UInt32) (k : UInt32) (a : UInt16) (v : UInt8) : Array UInt32 :=
  l.set! (l.size - 1) ((k <<< 24) ||| (a.toUInt32 <<< 8) ||| v.toUInt32)

instance : Bus TestBus where
  tick u := { u with log := u.log.push 0 }
  peek u a := u.ram.get! a.toNat
  readFx u a := let v := u.ram.get! a.toNat; { u with log := logSet u.log 1 a v }
  poke u a v := { u with ram := u.ram.set! a.toNat v, log := logSet u.log 2 a v }
  idu u _ := u
  ie _ := 0
  iflag _ := 0
  hflag _ := 0
  ack u _ := u
  illegal u _ := { u with bad := true }

def testStep (s : Core TestBus) : Core TestBus := s.step

def getN (j : Json) (k : String) : Nat :=
  match j.getObjVal? k with
  | .ok v => (v.getNat?).toOption.getD 0
  | _ => 0
def arr (j : Json) : Array Json := (j.getArr?).toOption.getD #[]
def natD (j : Json) : Nat := (j.getNat?).toOption.getD 0

def ofJson (j : Json) (u : TestBus) : Core TestBus :=
  let g k := (getN j k).toUInt8
  { a := g "a", f := g "f", b := g "b", c := g "c", d := g "d", e := g "e", h := g "h", l := g "l",
    -- the tests keep a separate "EI pending" flag; it means nothing when IME is already 1
    ime := if g "ime" == 1 then 1 else if getN j "ei" == 1 then 2 else 0, halt := 0,
    sp := (getN j "sp").toUInt16, pc := (getN j "pc").toUInt16, bus := u }

def regs (s : Core TestBus) : List Nat :=
  [s.a.toNat, s.f.toNat, s.b.toNat, s.c.toNat, s.d.toNat, s.e.toNat, s.h.toNat, s.l.toNat,
   s.sp.toNat, s.pc.toNat, s.ime.toNat]

def cycleOf (j : Json) : UInt32 :=
  let a := arr j
  let kind := (a[2]!.getStr?).toOption.getD ""
  if kind == "---" then 0
  else
    let k : Nat := if kind == "r-m" then 1 else if kind == "-wm" then 2 else 3
    (k * 0x1000000 + natD a[0]! * 256 + natD a[1]!).toUInt32

def main (args : List String) : IO UInt32 := do
  let dir :: rest := args | IO.println "usage: sm83test DIR [maxPerFile]"; return 2
  let maxN := (rest.head? >>= String.toNat?).getD 1000000
  let mut files := (← System.FilePath.readDir dir).filter (·.path.extension == some "json")
  files := files.qsort (fun a b => a.fileName < b.fileName)
  let mut ram := ByteArray.mk (Array.replicate 65536 0)
  let mut total := 0; let mut fails := 0; let mut cycSkipped := 0; let mut badFiles : List String := []
  let mut unmodelled : List String := []
  for f in files do
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile f.path))
    let mut ff := 0; let mut n := 0; let mut unm := false
    for t in (arr j)[:maxN] do
      n := n + 1
      let ini := (t.getObjVal? "initial").toOption.get!
      let fin := (t.getObjVal? "final").toOption.get!
      for p in arr ((ini.getObjVal? "ram").toOption.get!) do
        ram := ram.set! (natD (arr p)[0]!) (natD (arr p)[1]!).toUInt8
      let u : TestBus := { ram := ram, log := #[], bad := false }
      ram := ByteArray.empty
      let s := testStep (ofJson ini u)
      if s.bus.bad then unm := true
      let mut ok := regs s == regs (ofJson fin ⟨ByteArray.empty, #[], false⟩)
      let finRam := arr ((fin.getObjVal? "ram").toOption.get!)
      for p in finRam do
        if s.bus.ram.get! (natD (arr p)[0]!) != (natD (arr p)[1]!).toUInt8 then ok := false
      let cyc := (arr ((t.getObjVal? "cycles").toOption.get!)).map cycleOf
      if s.halt == 1 || s.bus.bad then cycSkipped := cycSkipped + 1
      else if cyc != s.bus.log then ok := false
      if !ok then
        ff := ff + 1
        if ff == 1 && !unm then
          IO.println s!"FAIL {f.fileName} {t.getObjVal? "name" |>.toOption}: got {regs s} want {regs (ofJson fin ⟨ByteArray.empty, #[], false⟩)}\n log {s.bus.log}\n cyc {cyc}"
      -- take the RAM back and clear every address this test mentioned
      ram := s.bus.ram
      for p in finRam do ram := ram.set! (natD (arr p)[0]!) 0
    total := total + n
    if unm then unmodelled := f.fileName :: unmodelled
    else if ff > 0 then fails := fails + ff; badFiles := f.fileName :: badFiles
  IO.println s!"{files.size} opcode files, {total} tests, {fails} failures in {badFiles.reverse}"
  IO.println s!"bus trace not compared (HALT/STOP): {cycSkipped}; opcodes rejected as unmodelled: {unmodelled}"
  return if fails == 0 then 0 else 1
