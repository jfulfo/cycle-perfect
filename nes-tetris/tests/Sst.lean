/-
  SingleStepTests/65x02, set nes6502, against the CPU core of the model: registers, memory and
  every bus access of every cycle (address, value, direction).
  usage: sst DIR   where DIR holds the files made by tools/sst_convert.py
  With a second argument `break` the core is given a wrong bus (one cycle's address is changed): all must fail.
-/
import NesLean.Cpu
open NES

structure Flat where
  ram : ByteArray
  log : Array UInt32
  broken : Bool
def acc (a : UInt16) (v : UInt8) (w : Bool) : UInt32 := (a.toUInt32 <<< 16) ||| (v.toUInt32 <<< 8) ||| (if w then 1 else 0)
instance : Bus Flat where
  tick b := b
  peek b a := b.ram.get! a.toNat
  readFx b a := let v := b.ram.get! a.toNat; { b with log := b.log.push (acc (if b.broken && b.log.size == 1 then a ^^^ 1 else a) v false) }
  idleFx b a := let v := b.ram.get! a.toNat; { b with log := b.log.push (acc (if b.broken && b.log.size == 1 then a ^^^ 1 else a) v false) }
  poke b a v := { b with ram := b.ram.set! a.toNat v, log := b.log.push (acc a v true) }
  poke2 b a v := { b with ram := b.ram.set! a.toNat v, log := b.log.push (acc a v true) }
  stop b _ := { b with log := #[] }

def nats (l : String) : Array Nat := Id.run do
  let mut r := #[]
  let mut n := 0
  for c in l.toUTF8.data do
    if c == 32 then r := r.push n; n := 0 else n := n * 10 + (c.toNat - 48)
  return r.push n

/-- one test; the memory is cleaned up afterwards -/
def runTest (ram : ByteArray) (t : Array Nat) (broken : Bool) : Bool × ByteArray := Id.run do
  let g (i : Nat) := t[i]!
  let mut ram := ram
  let mut i := 7
  let n := g i
  i := i + 1
  for _ in [0:n] do ram := ram.set! (g i) (g (i+1)).toUInt8; i := i + 2
  let c : Core Flat := { pc := (g 1).toUInt16, s := (g 2).toUInt8, a := (g 3).toUInt8, x := (g 4).toUInt8, y := (g 5).toUInt8, p := (g 6).toUInt8, early := 0, bus := ⟨ram, #[], broken⟩ }
  let c := c.step
  let mut ok := c.pc.toNat == g i && c.s.toNat == g (i+1) && c.a.toNat == g (i+2) && c.x.toNat == g (i+3) && c.y.toNat == g (i+4) && c.p.toNat == g (i+5)
  i := i + 6
  let m := g i
  i := i + 1
  let j0 := i
  for _ in [0:m] do ok := ok && c.bus.ram.get! (g i) == (g (i+1)).toUInt8; i := i + 2
  let k := g i
  i := i + 1
  ok := ok && c.bus.log.size == k
  for q in [0:k] do ok := ok && c.bus.log[q]! == acc (g i).toUInt16 (g (i+1)).toUInt8 (g (i+2) == 1); i := i + 3
  let mut r := c.bus.ram
  for q in [0:n] do r := r.set! (g (8 + 2*q)) 0
  for q in [0:m] do r := r.set! (g (j0 + 2*q)) 0
  return (ok, r)

def main (args : List String) : IO UInt32 := do
  let dir := args.head!
  let broken := args.length > 1
  let mut bad := 0; let mut tot := 0; let mut ops := 0
  let mut ram : ByteArray := ⟨Array.replicate 65536 0⟩
  for op in [0:256] do
    if decode op.toUInt8 == .no then continue
    let hex := (Nat.toDigits 16 op).asString
    let lines ← IO.FS.lines s!"{dir}/{if hex.length < 2 then "0" ++ hex else hex}.txt"
    let mut b := 0
    for l in lines do
      let (ok, r) := runTest ram (nats l) broken
      ram := r
      if !ok then b := b + 1
    if b != 0 && !broken then IO.println s!"opcode {hex}: {b} of {lines.size} wrong"
    bad := bad + b; tot := tot + lines.size; ops := ops + 1
  IO.println s!"{ops} opcodes, {tot} tests, {bad} mismatches"
  return if bad == 0 && tot != 0 then 0 else 1
