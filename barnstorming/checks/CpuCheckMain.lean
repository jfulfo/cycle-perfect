import Mach.Cpu
/-! Runs the processor model of the theorems (`Mach/Cpu.lean`) on the SingleStepTests data: registers, flags and every listed
memory cell after one instruction.  Usage: `python3 -I tools/sst2txt.py DIR | .lake/build/bin/cpucheck` -/
open Mach.Mos

structure Cells where
  l : List (Nat × Nat)

def Cells.get (m : Cells) (a : Nat) : Nat := match m.l.find? (fun p => p.1 == a) with | some p => p.2 | none => 0

instance : Bus Cells where
  rd m a := m.get a
  wr m a v := ⟨(a, v) :: m.l⟩

def flags (p : Nat) (s : Cpu) : Cpu :=
  { s with c := p.testBit 0, z := p.testBit 1, i := p.testBit 2, d := p.testBit 3, v := p.testBit 6, n := p.testBit 7 }

/-- A state of the test data: registers and memory, and what is left of the line. -/
def read : List Nat → Option (Cpu × Cells × List Nat)
  | pc :: sp :: a :: x :: y :: p :: n :: l =>
    let rec go : Nat → List Nat → List (Nat × Nat) → List (Nat × Nat) × List Nat
      | n + 1, a :: v :: l, acc => go n l ((a, v) :: acc)
      | _, l, acc => (acc, l)
    let (cells, l) := go n l []
    some (flags p { a := a, x := x, y := y, sp := sp, pc := pc, c := false, z := false, i := false, d := false, v := false, n := false }, ⟨cells⟩, l)
  | _ => none

def check (l : List Nat) : Bool :=
  match l with
  | _ :: l => match read l with
    | some (s, m, l) => match read l with
      | some (s', m', _) => match step s m with
        | some (t, mt) => t == s' && m'.l.all fun p => mt.get p.1 == p.2
        | none => false
      | none => false
    | none => false
  | [] => false

def main : IO UInt32 := do
  let h ← IO.getStdin
  let mut ok := 0
  let mut bad := 0
  let mut badOps : List Nat := []
  let mut ops : List Nat := []
  repeat
    let line ← h.getLine
    if line.isEmpty then break
    let l := (line.trimAscii.toString.splitOn " ").map String.toNat!
    let op := l.headD 999
    if ops.headD 999 != op then ops := op :: ops
    if check l then ok := ok + 1 else
      bad := bad + 1
      if !badOps.contains op then badOps := op :: badOps
  IO.println s!"opcodes {ops.length} ok {ok} bad {bad} {badOps}"
  return if bad == 0 then 0 else 1
