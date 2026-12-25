import DK.Top.Good
import DK.LinkJR
import DK.Seg.MA
import DK.Seg.Xc
import DK.Seg.MB
import DK.Seg.MC
/-!
Which ROM bytes does the proof use?  (Not part of the proof.)  Runs the certificates and the 32 pieces once more and notes, for every instruction,
its bytes and the ROM bytes whose change alters its result (data).  Output: one line for each run of addresses.
-/
open DK
def lowMask (n : Nat) : Nat := 2 ^ (8 * n) - 1
/-- ROM with the bytes `lo` ≤ a < `hi` inverted, except `p` ≤ a < `q` -/
def inv (R lo hi p q : Nat) : Nat := let m := (lowMask hi) ^^^ (lowMask lo); R ^^^ (m &&& ((lowMask 16384 ^^^ lowMask q) ||| lowMask p))
abbrev Marks := IO.Ref (Array Nat)
def res (R T : Nat) (A : AS) : String := toString (repr (astep R T A))
partial def data (R T p q : Nat) (A : AS) (r : String) (mk : Marks) (lo hi : Nat) : IO Unit := do
  if res (inv R lo hi p q) T A == r then return
  if hi - lo ≤ 1 then mk.modify fun a => a.modify lo (· ||| 2) else
    let m := (lo + hi) / 2; data R T p q A r mk lo m; data R T p q A r mk m hi
mutual
partial def tr (R T : Nat) (d : Drive) (mk : Marks) (n : Nat) (s : AS) : IO Unit := do if n == 0 || d.stops s.pc then return else gg R T d mk (n - 1) s
partial def gg (R T : Nat) (d : Drive) (mk : Marks) (n : Nat) (s : AS) : IO Unit := do
  if ended T s || s.pc == goal then return
  for p in pieces d s do
    let q := match code (romb R) p.2.pc with | some r => r.2 | none => p.2.pc
    mk.modify fun a => (List.range (q - p.2.pc)).foldl (fun a i => a.modify (p.2.pc + i) (· ||| 1)) a
    data R T p.2.pc q p.2 (res R T p.2) mk 0 16384
    match astep R T p.2 with | some l => for r in l do if n > 0 then tr R T d mk n r.2 | none => pure ()
end
def report (nm : String) (a : Array Nat) : IO Unit := do
  for (b, w) in [(1, "run"), (2, "read")] do
    let mut i := 0; let mut c := 0; let mut out := ""
    while i < 16384 do
      if a[i]! &&& b != 0 then
        let j := i
        while i < 16384 && a[i]! &&& b != 0 do i := i + 1; c := c + 1
        let h (n : Nat) := String.ofList (Nat.toDigits 16 n)
        out := out ++ s!" {h j}-{h (i - 1)}"
      else i := i + 1
    IO.println s!"{nm} {w} {c} bytes:{out}"
  (← IO.getStdout).flush
def certs : List (String × Cert) := [("D0", Seg.D0), ("D1", Seg.D1), ("D2", Seg.D2), ("D3", Seg.D3), ("D4", Seg.D4), ("D5", Seg.D5), ("D6", Seg.D6), ("D7", Seg.D7), ("E1", Seg.E1), ("E2", Seg.E2), ("F", Seg.F), ("G0", Seg.G0), ("G1", Seg.G1), ("G2", Seg.G2), ("G3", Seg.G3), ("G4", Seg.G4), ("G5", Seg.G5), ("G6", Seg.G6), ("G7", Seg.G7), ("G8", Seg.G8), ("H", Seg.H), ("K1", Seg.K1), ("K3", Seg.K3), ("MA", Seg.MA), ("MB", Seg.MB), ("MC", Seg.MC), ("P", Seg.P), ("S", Seg.S)]
def main (args : List String) : IO Unit := do
  let all : Marks ← IO.mkRef (Array.replicate 16384 0)
  let go1 (nm : String) (f : Marks → IO Unit) : IO Unit := do
    if args.isEmpty || args.contains nm then
      let mk : Marks ← IO.mkRef (Array.replicate 16384 0)
      f mk; let a ← mk.get; report nm a; all.modify fun b => (Array.range 16384).map fun i => a[i]! ||| b[i]!
  go1 "J" fun mk => do for p in Ex.LJ do gg rom Ex.TJ p.d mk p.k p.A.tag
  go1 "R" fun mk => do for p in Ex.LR do gg rom Ex.TR p.d mk p.k p.A.tag
  for (nm, c) in certs do go1 nm fun mk => do for A in c.ns.flat do if !c.exit A then gg rom c.T c.d mk 3000 A
  -- the timer piece, run as in DK/Timer.lean, around every change of the clock's stage
  go1 "X" fun mk => do
    for f in [0, 1, 210, 211, 212, 846, 847, 848, 849, 850, 1102, 1103, 1104, 1105, 1106, 1107, 1229] do
      for m in (if f < timeUp then [0] else [1, 2]) do gg rom Seg.X.T (dX (1 <<< 0x19C5)) mk 300 { aX with sto := clockSto (clock f) m }
    gg rom Seg.X.T (dX 0) mk 300 (midA ((0x6200, .k 0) :: mask0))
    gg rom Seg.X.T (dX (1 <<< 0xD2)) mk 300 (midA ((0x6200, lifeV) :: mask0))
  report "ALL" (← all.get)
