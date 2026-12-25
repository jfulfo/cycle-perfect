import Dragster.Machine.Cpu

/-! Compares `Mos.step` with the SingleStepTests data (converted by `tools/sst_convert.py`).
Each line: pc s a x y p, final pc s a x y p, then `n a v ...` for initial RAM and for final RAM. -/

open Dragster.Mos

instance : Bus (List (Nat × Nat)) where
  rd m a := (m.lookup a).getD 0
  wr m a v := (a, v) :: m

def mk : List Nat → Cpu
  | [pc, s, a, x, y, p] => Cpu.setStatus ⟨a, x, y, s, pc, false, false, false, false, false, false⟩ p
  | _ => ⟨0, 0, 0, 0, 0, false, false, false, false, false, false⟩

def pairs : Nat → List Nat → List (Nat × Nat) × List Nat
  | n + 1, a :: v :: l => let r := pairs n l; ((a, v) :: r.1, r.2)
  | _, l => ([], l)

def checkLine (l : List Nat) : Bool :=
  let s0 := mk (l.take 6)
  let s1 := mk ((l.drop 6).take 6)
  match l.drop 12 with
  | n :: r =>
    let (m0, r) := pairs n r
    match r with
    | k :: r =>
      let (m1, _) := pairs k r
      match step s0 m0 with
      | some (t, m) => t == s1 && m1.all fun (a, v) => rd m a == v
      | none => false
    | _ => false
  | _ => false

def main (args : List String) : IO UInt32 := do
  let mut bad := 0
  let mut tot := 0
  for f in args do
    let mut fb := 0
    let mut n := 0
    for line in ← IO.FS.lines f do
      n := n + 1
      unless checkLine ((line.splitOn " ").map String.toNat!) do
        if fb == 0 then IO.println s!"{f}: first mismatch: {line}"
        fb := fb + 1
    if fb != 0 then IO.println s!"{f}: {fb} of {n} wrong"
    bad := bad + fb; tot := tot + n
  IO.println s!"{args.length} opcodes, {tot} tests, {bad} mismatches"
  return if bad == 0 && tot != 0 then 0 else 1
