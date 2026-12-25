import DK.Cpu
/-! Compares `DK.step` with SingleStepTests/z80 (converted by tools/sstconv_lean.py): one line per test,
initial state, final state, then `n a v ..` for both memories. -/
open DK
structure TMem where
  l : List (Nat × Nat)
  x : Nat
instance : Bus TMem where
  rd m a := (m.l.lookup a).getD 0
  wr m a v := { m with l := (a, v) :: m.l }
  xy m := m.x
def flags (f : Nat) (r : File Nat) : File Nat :=
  { r with sf := bitn f 7, zf := bitn f 6, hf := bitn f 4, pf := bitn f 2, nf := bitn f 1, cy := bitn f 0, xf := f &&& 0x28 }
def mk (m : TMem) : List Nat → St TMem
  | [pc, sp, a, f, b, c, d, e, h, l, ix, iy] =>
    ⟨flags f ⟨a, b, c, d, e, h, l, ix / 256, ix % 256, iy / 256, iy % 256, 0,0,0,0,0,0,0,0,0⟩, sp, pc, m⟩
  | _ => ⟨⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩, 0, 0, m⟩
def pairs : Nat → List Nat → List (Nat × Nat) × List Nat
  | n + 1, a :: v :: l => let r := pairs n l; ((a, v) :: r.1, r.2)
  | _, l => ([], l)
/-- `none`: opcode not in the model -/
def checkLine (l : List Nat) : Option Bool :=
  match l.drop 24 with
  | n :: r =>
    let (m0, r) := pairs n r
    match r with
    | k :: r =>
      let want := mk (TMem.mk [] 0) ((l.drop 12).take 12)
      (step (mk (TMem.mk m0 want.f.xf) (l.take 12))).map fun s =>
        { s.f with t := 0, u := 0 } == want.f && s.sp == want.sp && s.pc == want.pc &&
          (pairs k r).1.all fun (a, v) => rd s.m a == v
    | _ => some false
  | _ => some false
def main (args : List String) : IO UInt32 := do
  let mut bad := 0; let mut tot := 0; let mut files := 0; let mut skip : List String := []
  for f in args do
    let mut fb := 0; let mut sk := 0; let mut n := 0
    for line in ← IO.FS.lines f do
      n := n + 1
      match checkLine ((line.splitOn " ").map String.toNat!) with
      | none => sk := sk + 1
      | some true => pure ()
      | some false =>
        if fb == 0 then IO.println s!"{f}: {line}"
        fb := fb + 1
    if sk == n then skip := f :: skip else do files := files + 1; tot := tot + n - sk
    if sk != 0 && sk != n then IO.println s!"{f}: partly outside the model ({sk} of {n})"
    if fb != 0 then IO.println s!"{f}: {fb} of {n} wrong"
    bad := bad + fb
  IO.println s!"tested {files} opcodes, {tot} tests, {bad} mismatches; not in the model: {skip.length} opcodes"
  return if bad == 0 && tot != 0 then 0 else 1
