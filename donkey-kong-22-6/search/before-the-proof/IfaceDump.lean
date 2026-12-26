-- Prints the tables and cell sets of the theorem as Lean has them, for iface.h.  Copy to lean/, then: lake env lean IfaceDump.lean > tables.txt
import DK.Top.Final
namespace DK
/-- the tables exactly as the theorem uses them (through `parts` where it does): name, address, class, lo, hi -/
def dumpT (nm : String) (T : Nat) : IO Unit := do
  let out ← IO.getStdout
  for a in [0x6000:0x7800] do
    if isCell a then out.putStrLn s!"T {nm} {a} {gl T a / 65536} {gl T a % 256} {gl T a / 256 % 256}"
#eval do
  for (n, T) in [("H", parts.H.T), ("P", parts.P.T), ("K1", parts.K1.T), ("K3", parts.K3.T), ("E1", parts.E1.T), ("E2", parts.E2.T), ("S", parts.S.T), ("F", parts.F.T),
      ("J", parts.tJ), ("J1", parts.tJ1), ("R", parts.tR), ("X", parts.tX), ("MA", Seg.MA.T), ("MB", Seg.MB.T), ("MC", Seg.MC.T)] do dumpT n T
  for (x, i) in parts.D.zipIdx do dumpT s!"D{i}" x.2.T
  for (x, i) in parts.G.zipIdx do dumpT s!"G{i}" x.2.T
#eval do for a in [0x6000:0x7800] do if owned a || moveCell a || timerCell a then IO.println s!"C {a} {if owned a then 1 else 0} {if moveCell a then 1 else 0} {if timerCell a then 1 else 0}"
end DK
