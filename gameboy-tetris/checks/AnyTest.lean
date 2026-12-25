/-
  anytest ROM MOVIE EDGES COVER quick|full|bad: the finite checks of the theorem about
  every start-up state, with times, and negative controls. For testing only.
-/
import GBLean.Tables
open GB
deriving instance Inhabited for GB.Edge
def timed (s : String) (f : Unit → Bool) : IO Bool := do
  let t0 ← IO.monoMsNow
  let r := f ()
  if r then IO.print "" 
  let t1 ← IO.monoMsNow
  IO.println s!"{s}: {r}  ({t1 - t0} ms)"
  (← IO.getStdout).flush
  return r
def main (args : List String) : IO UInt32 := do
  let [romf, movf, ef, cf, what] := args | IO.eprintln "anytest ROM MOVIE EDGES COVER quick|full|bad"; return 2
  let rom ← IO.FS.readBinFile romf
  let mv ← IO.ofExcept ((Movie.parse rom (← IO.FS.readBinFile movf)).mapError IO.userError)
  let es := edgesOf (← IO.FS.readBinFile ef)
  let cover := coverOf (← IO.FS.readBinFile cf)
  let φs := [6246, 6251, 6252, 6253, 6254, 9999, 10000, 10001]  -- `firstPhases` in Closed/AnyTetris.lean
  let ψs := (es.toList.map (·.dst) ++ es.toList.map (·.src)).eraseDups
  let tgt := (es[(cover[0]!).2]!).dst
  let d := shiftOf rom mv tgt
  IO.println s!"{es.size} edges, {cover.size} routes, first phases {φs}, all phases {ψs}, target {tgt}, shift {d}"
  let mut ok := true
  ok := (← timed "join" fun _ => sameBut (node rom tgt) (joined rom mv) d) && ok
  ok := (← timed "mids" fun _ => midsPar rom φs) && ok
  ok := (← timed "cover" fun _ => coverOk φs es cover tgt d) && ok
  if what == "quick" then
    for mo in [Model.dmg0, .dmgABC, .mgb] do
      ok := (← timed "starts, 40 at 0" fun _ => startsOk rom φs mo 0 40) && ok
      ok := (← timed "starts, 40 at 9000" fun _ => startsOk rom φs mo 9000 40) && ok
    ok := (← timed "row" fun _ => rowOk rom ψs φs[0]! ((es.toList.filter fun e => e.src == φs[0]!).take 100)) && ok
  else if what == "full" then
    ok := (← timed "edges" fun _ => edgesPar rom ψs es) && ok
    ok := (← timed "starts" fun _ => startsPar rom φs) && ok
  else
    -- every line below must say false
    let i := (cover[0]!).1
    let e := es[i]!
    let one (e : Edge) := rowOk rom ψs e.src [e]
    let _ ← timed s!"edge {i} as it is (must be true)" fun _ => one e
    let mut any := false
    any := (← timed "reset one frame later" fun _ => one { e with n := e.n + 1 }) || any
    any := (← timed "reset one frame earlier" fun _ => one { e with n := e.n - 1 }) || any
    any := (← timed "divider shift off by one M-cycle" fun _ => one { e with d := e.d + 4 }) || any
    any := (← timed "wrong target phase" fun _ => one { e with dst := tgt + 1 }) || any
    any := (← timed "one frame too few after the reset" fun _ => one { e with q := e.q - 1 }) || any
    any := (← timed "a route with another wait" fun _ => coverOk φs es (cover.set! 5000 (cover[5001]!)) tgt d) || any
    any := (← timed "a missing route" fun _ => coverOk φs es (cover.take 16383) tgt d) || any
    any := (← timed "movie with another byte just before we join it" fun _ => sameBut (node rom tgt) (joined rom { mv with pre := mv.pre.set 12 0x80 }) d) || any
    any := (← timed "start with a wrong phase list" fun _ => coverOk [φs[0]!] es cover tgt d) || any
    ok := !any
  IO.println (if ok then "ALL AS EXPECTED" else "NOT AS EXPECTED")
  return if ok then 0 else 1
