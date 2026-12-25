import DK.Row
import Std.Data.HashMap
/-! Untrusted: finds the rows that can be reached from the start, with the same functions that the kernel evaluates afterwards; prints rows and steps. -/
open DK DK.Row DK.Ex Std
unsafe def outsI (N : Nat) : IO (Bool × Array (Nat × Nat)) := do
  let r ← IO.mkRef (#[] : Array (Nat × Nat))
  let q : Nat → Nat → Nat → Bool := fun N' w _ => match unsafeIO (r.modify fun a => a.push (N', w)) with | .ok _ => true | .error _ => false
  let ok := frame 0 q N 0 0
  if ok then return (true, ← r.get) else return (false, ← r.get)
def hx (n : Nat) : String := String.ofList (Nat.toDigits 16 n)
def showN (N : Nat) : String := " ".intercalate (cellL.filterMap fun a => let v := val N a; if v = 0 then none else some s!"{hx a}={hx (v - 256)}")
def evOf (w : Nat) : Int := if w = 0 then -1 else ((List.range 9).find? fun j => w = onlyW j).map Int.ofNat |>.getD (-2)
def startRow : Nat := [(0x6200, 1), (0x6203, 0x3F), (0x6205, 0xF0), (0x620F, 1), (0x6215, 0), (0x6216, 0), (0x6217, 0), (0x6218, 0), (0x621E, 0), (0x621F, 0), (0x6220, 0), (0x6221, 0), (0x6222, 0), (0x6291, 1)].foldl (fun n p => put n p.1 p.2) 0
/-- table (0 ground, 1 ladder, 2 flight) and code -/
def codeN (N : Nat) : Nat × Nat := if is N 0x6216 1 then (2, enc firstL N) else if is N 0x6215 0 then (0, enc groundL N) else (1, enc ladderL N)
def rowN (c : Nat × Nat) : Nat := dec (if c.1 = 2 then firstL else if c.1 = 0 then groundL else ladderL).reverse c.2 0
unsafe def explore (args : List String) : IO UInt32 := do
  let cap := (args.head?.bind String.toNat?).getD 1000
  let mut ids : HashMap (Nat × Nat) Nat := {}
  let mut rows : Array (Nat × Nat) := #[]
  ids := ids.insert (codeN startRow) 0; rows := rows.push (codeN startRow)
  let mut i := 0; let mut bad := 0; let mut frames := 0; let mut maxl := 0; let mut fl := 0; let mut big := 0; let mut msgs := 0
  let h ← IO.FS.Handle.mk (args.getD 1 "../private/rows.txt") .write
  while i < rows.size && i < cap do
    let c0 := rows[i]!
    let N := rowN c0
    if codeN N != c0 then IO.println "code and row differ"
    h.putStrLn s!"N {i} {c0.1} {c0.2}"
    let air := c0.1 == 2
    if air then fl := fl + 1
    let mut fr : Array (Nat × String) := #[(N, "")]
    let mut k := 0
    while fr.size > 0 && k < 200 && fr.size < 100 do
      k := k + 1
      let mut nx : Array (Nat × String) := #[]
      let mut seen : HashMap (Nat × String) Unit := {}
      for (M, e) in fr do
        frames := frames + 1
        let (ok, os) ← outsI M
        if !ok then
          bad := bad + 1
          if bad ≤ 60 then IO.println s!"FAILS row {i} frame {k}: {showN M}"
        for (M', w) in os do
          let ev := evOf w
          let e' := if ev == -1 then e else e ++ s!" {ev}@{k}"
          -- a state in the air that is reached more than once from one frame becomes a row of its own (see `fly`)
          let twice := air && is M' 0x6216 1 && ((os.filter fun o => o.1 &&& airM == M' &&& airM && o.2 == w).size > 1)
          if air && is M' 0x6216 1 && !twice then
            let c := M' &&& airM
            if !seen.contains (c, e') then seen := seen.insert (c, e') (); nx := nx.push (c, e')
          else for M2 in [M'] do
            let c := codeN M2
            if !seen.contains (c.2, e') then
              seen := seen.insert (c.2, e') ()
              let t ← match ids[c]? with | some t => pure t | none => do let t := rows.size; ids := ids.insert c t; rows := rows.push c; pure t
              h.putStrLn s!"E {i} {t} {k}{e'}"
      fr := nx
      if fr.size > big then big := fr.size
      if fr.size > 0 && k > maxl then maxl := k
    h.putStrLn s!"L {i} {k}"
    if fr.size > 0 then
      msgs := msgs + 1
      if msgs ≤ 6 then
        IO.println s!"does not end: row {i} after {k} frames, {fr.size} cases: {showN N}"
        for (M, e) in fr.toList.take 3 do IO.println s!"     {e} | {showN M}"
    i := i + 1
    if i % 1000 == 0 then IO.println s!"{i} of {rows.size} rows, {fl} flights, {frames} frames, longest {maxl}, most cases {big}, {bad} fail, {msgs} without end"; (← IO.getStdout).flush
  h.flush
  IO.println s!"END {i} of {rows.size} rows, {fl} flights, {frames} frames, longest {maxl}, most cases {big}, {bad} fail, {msgs} without end"
  return 0
partial def alive (K : Know) : Tr → List AS | .leaf s => [s] | .br l => l.flatMap fun r => if r.1.all fun c => c.may K then alive K r.2 else []
def shV (v : V) : String := s!"{hx v.lo}-{hx v.hi}&{v.z}"
partial def walk (T : Nat) (L : List Piece) (g : AS → Option Nat) (es : List (Nat × AS)) (i : Nat) (k : Kn) (d : Nat) : IO Unit := do
  let K := know rom T k
  let pre := String.ofList (List.replicate d ' ')
  for A in alive K (atP L i).t do
    let tgt := match g A with | some j => some (T, (atP L j).A) | none => endOf es A
    let regs (B : AS) := [(A.f.a, B.f.a), (A.f.b, B.f.b), (A.f.c, B.f.c), (A.f.d, B.f.d), (A.f.e, B.f.e), (A.f.h, B.f.h), (A.f.l, B.f.l), (A.f.xh, B.f.xh), (A.f.xl, B.f.xl)]
    match tgt with
    | none => IO.println s!"{pre}{i} -> {hx A.pc} NO END"
    | some (T', B) =>
      let ok := dynOk T' B K A
      IO.println s!"{pre}{i} -> {hx A.pc} {if ok then "ok" else "NOT OK"}"
      if !ok then
        for (v, w) in regs B do if !okV K v w.lo w.hi w.z then IO.println s!"{pre}   register {shV v} value {match v.at K with | some (.n x) => hx x | _ => "?"} wanted {shV w}"
        for p in A.sto do if !okC T' B.sto K p then IO.println s!"{pre}   cell {hx p.1} {shV p.2} value {match p.2.at K with | some (.n x) => hx x | _ => "?"} table {hx (gl T' p.1)}"
      let N1 := upd K k.1 A.sto
      match g A with
      | some j => walk T L g es j (N1, regsOf K A.f) (d + 1)
      | none => IO.println s!"{pre} END {showN N1}"
unsafe def main (args : List String) : IO UInt32 := do
  if args.head? == some "trace" then
    let ps := (args.drop 1).map fun t => match t.splitOn "=" with | [a, b] => (a.toNat?.getD 0, b.toNat?.getD 0) | _ => (0, 0)
    let N := ps.foldl (fun n p => put n p.1 p.2) 0
    for M in splitJ N do
      IO.println "CASE J"; walk TJ LJ gJ EsJ 0 (M, 0) 0
      let r ← IO.mkRef (#[] : Array Nat)
      let ok := runJ (fun N' => match unsafeIO (r.modify fun a => a.push N') with | .ok _ => true | .error _ => false) M
      IO.println s!"runJ {ok}"
      for N5 in ← r.get do for M5 in splitR N5 do
        IO.println s!"CASE R {showN M5}"; walk TR LR gR EsR 0 (M5, 0) 0
        IO.println s!"runR {runR 0 (fun _ _ _ => true) 0 0 M5}"
    return 0
  explore args
