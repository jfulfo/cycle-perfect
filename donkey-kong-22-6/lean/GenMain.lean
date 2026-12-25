import DK.Graph
import Std.Data.HashMap
/-! Untrusted search for the certificate: grows the table of ranges and collects one symbolic state per join point and call
context, until everything is closed under execution.  The theorems recheck the result in the kernel. -/
open DK Std

def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)
def hx4 (n : Nat) : String := let s := hex n; "".pushn '0' (4 - s.length) ++ s

def readRom : IO Nat := do
  let dir := (← IO.getEnv "DKROM").getD "../rom"
  let mut bs : List UInt8 := []
  for n in ["c_5et_g.bin", "c_5ct_g.bin", "c_5bt_g.bin", "c_5at_g.bin"] do
    bs := bs ++ (← IO.FS.readBinFile s!"{dir}/{n}").toList
  return bs.foldr (fun b acc => acc * 256 + b.toNat) 0

instance : Inhabited DK.R := ⟨.a⟩
structure Cell where
  lo : Nat
  hi : Nat
  c : Nat := 0
deriving Inhabited

def table (g : Array Cell) : Nat := g.foldr (fun c acc => acc * 16777216 + c.lo + 256 * c.hi + 65536 * c.c) 0

inductive Why | widen (a a' lo hi : Nat) | other (s : String)

/-- why does this list of micro-operations fail? -/
def diag (R T : Nat) : List U → AS → Why
  | [], _ => .other "no failure"
  | u :: us, s => match aU R T [u] s [] with
    | some ((_, s') :: _) => match us with
      | [] => .other "end"
      | _ => match u with
        | .goto _ | .jump .. => .other "end"
        | _ => diag R T us s'
    | _ => match u with
      | .st h l v => let h := h.av s.f; let l := l.av s.f; let v := v.av s.f
        .widen (h.lo * 256 + l.lo) (h.hi * 256 + l.hi) v.lo v.hi
      | .jump h l => let h := h.av s.f; let l := l.av s.f
        .other s!"jump {hx4 (h.lo * 256 + l.lo)}..{hx4 (h.hi * 256 + l.hi)}"
      | _ => .other s!"{repr u}"

def isK (v : V) : Bool := v.lo == v.hi
def joinV (v w : V) : V :=
  let e := match v.e, w.e with | some x, some y => if x.beq y then some x else none | _, _ => none
  let z := if v.z == w.z then v.z else 0
  let r := V.mk' e (min v.lo w.lo, max v.hi w.hi)
  if z == 0 || isK r then r else { r with z := z }
def joinF (f g : File V) : File V :=
  ⟨joinV f.a g.a, joinV f.b g.b, joinV f.c g.c, joinV f.d g.d, joinV f.e g.e, joinV f.h g.h, joinV f.l g.l, joinV f.xh g.xh,
   joinV f.xl g.xl, joinV f.yh g.yh, joinV f.yl g.yl, joinV f.sf g.sf, joinV f.zf g.zf, joinV f.hf g.hf, joinV f.pf g.pf,
   joinV f.nf g.nf, joinV f.cy g.cy, joinV f.xf g.xf, V.top, V.top⟩

def ladderCuts : List Nat := [0x1B, 0x1C, 0x23, 0x24, 0x2B, 0x2C, 0x33, 0x34, 0x53, 0x54, 0x5B, 0x5C, 0x7B, 0x7C, 0xA3, 0xA4, 0xAB, 0xAC, 0xCB, 0xCC, 0xD3, 0xD4, 0xDB, 0xDC, 0xE3, 0xE4]
/-- jump to the full range where a join still grows -/
def widenF (o j : File V) : File V :=
  let w (a b : V) : V := if a.lo == b.lo && a.hi == b.hi then b else .top
  { j with a := w o.a j.a, b := w o.b j.b, c := w o.c j.c, d := w o.d j.d, e := w o.e j.e, h := w o.h j.h, l := w o.l j.l }
/-- which cut helps at this instruction -/
def cutAt (R pc : Nat) : Option (DK.R × List Nat) :=
  if pc == 0x28 || pc == 0x2E5 then some (.a, List.range' 1 40) else
  if pc == 0x02C3 || pc == 0x30A7 then some (.l, List.range' 0xC1 63) else
  if pc == 0x2371 then some (.a, ladderCuts) else
  if pc == 0x1C9B || pc == 0x1CB7 then some (.a, [1, 2, 3, 4]) else if pc == 0x1A7E then some (.b, List.range' 1 7) else
  if pc == 0x06CA then some (.a, List.range' 1 7) else
  if pc == 0x2926 then some (.a, [7]) else if pc == 0x292A || pc == 0x293F then some (.a, [8]) else if pc == 0x293B then some (.a, [4]) else
  match decode (romb R) pc with
  | some (.alu .cp (.n k), _) | some (.alu .sub (.n k), _) => some (.a, [k, k + 1])
  | some (.alu .and (.r .a), _) | some (.alu .or (.r .a), _) => some (.a, [1])
  | some (.dec (.r .a), _) => some (.a, [1, 2])
  | some (.djnz _, _) => some (.b, [1, 2])
  | _ => none

def showV (v : V) : String := if isK v then hex v.lo else s!"{hex v.lo}-{hex v.hi}" ++ (match v.e with | some _ => "*" | none => "")
def showA (s : AS) : String :=
  s!"{hx4 s.pc} a={showV s.f.a} b={showV s.f.b} c={showV s.f.c} de={showV s.f.d}:{showV s.f.e} hl={showV s.f.h}:{showV s.f.l} ix={showV s.f.xh}:{showV s.f.xl} iy={showV s.f.yh}:{showV s.f.yl} stk={(s.stk.takeWhile isK).map showV} sto={s.sto.map fun p => (hx4 p.1, showV p.2)}"

structure GS where
  g : Array Cell
  T : Nat
  nodes : HashMap (List Nat) AS := {}
  work : List (List Nat) := []
  widened : Bool := false
  errs : HashMap String Nat := {}
  joined : HashMap (List Nat) Nat := {}
  cutPcs : HashMap Nat Unit := {}
  cost : HashMap (List Nat) Nat := {}
  jump : Bool := false
  steps : Nat := 0
  start : Nat := 0
  cur : Nat := 0
  log : Bool := false
abbrev GM := StateT GS IO

def kreg (v : V) : Nat := if isK v then v.lo else 256
/-- join points are kept apart by call context and by these registers when they are known -/
def key (s : AS) : List Nat :=
  let coarse := s.pc == 0x2371 || s.pc == 0x239A || s.pc == 0x2DF1
  s.pc :: (s.stk.map kreg ++ [999] ++ (if s.pc == 0x2F9 then [s.f.e] else if s.pc == 0x2C4 then [s.f.l, s.f.a] else if (0x31C ≤ s.pc && s.pc ≤ 0x34F) then [s.f.h, s.f.l] else if s.pc == 0x6D2 then [s.f.b, s.f.c, s.f.h, s.f.l] else if coarse then [s.f.xh, s.f.xl] else if s.pc == 0x2376 then [s.f.a, s.f.b, s.f.c, s.f.h, s.f.l, s.f.xh, s.f.xl] else [s.f.b, s.f.c, s.f.xh, s.f.xl]).map kreg ++
    s.sto.flatMap fun p => [p.1, if (p.1 == 0x6203 || p.1 == 0x6205) && !isK p.2 then 1000 + p.2.lo else kreg p.2])

def addNode (s0 : AS) : GM Unit := do
  let s := { s0 with f := { s0.f with t := V.top, u := V.top } }
  let k := key s
  let st ← get
  match st.nodes[k]? with
  | none => set { st with nodes := st.nodes.insert k s, work := k :: st.work }
  | some o =>
    if s.sub st.T o then pure () else
      let cnt := st.joined[k]?.getD 0
      let st := { st with joined := st.joined.insert k (cnt + 1) }
      let j : AS := { o with f := (if cnt < 4 then joinF o.f s.f else widenF o.f (joinF o.f s.f)), stk := List.zipWith joinV o.stk s.stk, sto := List.zipWith (fun p q => (p.1, joinV p.2 q.2)) o.sto s.sto }
      set { st with nodes := st.nodes.insert k j, work := k :: st.work }

def err (m : String) : GM Unit := modify fun s => { s with errs := s.errs.insert m ((s.errs[m]?.getD 0) + 1) }

def cellName (a : Nat) : String := hx4 a
def widen (a a' lo hi : Nat) (who : AS) : GM Bool := do
  if a' - a > 0x400 then err s!"wild write {hx4 a}..{hx4 a'} at {showA who}"; return false
  let mut ok := true
  for x in [a:a' + 1] do
    let st ← get
    let c := st.g[x - 0x6000]!
    if a' < 0x4000 && a != a' then break
    if c.c == 4 && lo == hi && lo < 16 then
      let m := (c.lo + 256 * c.hi) ||| 1 <<< lo
      if m != c.lo + 256 * c.hi then set { st with g := st.g.set! (x - 0x6000) ⟨m % 256, m / 256, 4⟩, widened := true }
      continue
    if !isRam x || inStk x || c.c == 2 || c.c == 3 || (c.c ≥ 4 && !(fits st.T ⟨lo, hi, 0, none⟩ x)) then
      err s!"write to {hx4 a}..{hx4 a'} value {hex lo}-{hex hi} at {showA who}"; ok := false; break
    if (lo < c.lo || c.hi < hi) && !(fits st.T ⟨lo, hi, 0, none⟩ x) then
      if st.log then IO.println s!"  widen {hx4 x}: {hex c.lo}-{hex c.hi} with {hex lo}-{hex hi} at {hx4 who.pc} ctx {who.stk.map showV}"
      set { st with g := st.g.set! (x - 0x6000) (if st.jump && c.c == 0 then ⟨0, 255, 0⟩ else { c with lo := min lo c.lo, hi := max hi c.hi }), widened := true }
  if ok then modify fun s => { s with T := table s.g }
  return ok

partial def explore (R : Nat) (d : Drive) (first : Bool) (n : Nat) (s : AS) : GM Unit := do
  let st ← get
  set { st with steps := st.steps + 1 }
  if st.steps - st.start > 60000 then (if st.steps - st.start == 60001 then err s!"many paths from {hx4 st.cur}, now {showA s}" else pure ()); return
  if s.pc == goal then err s!"goal reached: {showA s}"; return
  if d.stops s.pc && !first then addNode s; return
  if ended st.T s then return
  if n == 0 then err s!"path too long at {showA s}"; return
  if !guardOk st.T d s then err s!"interrupt possible at {showA s}"
  let ps := match cutAt R s.pc with
    | some (q, l) => ((cutV (s.f.get q) l).filter (keepP (s.f.get q).z)).map fun w => { s with f := s.f.put w q }
    | none => [s]
  if ps.length > 1 then modify fun st => { st with cutPcs := st.cutPcs.insert s.pc () }
  for p in ps do
    let mut tries := 0
    while tries < 40 do
      tries := tries + 1
      let T := (← get).T
      match astep R T p with
      | some l =>
        for r in l do explore R d false (n - 1) r.2
        tries := 100
      | none =>
        match code (romb R) p.pc with
        | none => err s!"no instruction at {showA p}"; tries := 100
        | some c => match diag R T c.1 { p with pc := c.2 } with
          | .widen a a' lo hi => if !(← widen a a' lo hi p) then tries := 100
          | .other m => err s!"{m} at {showA p}"; tries := 100

/-- where to join: addresses that several jumps reach, and return addresses; not inside a few short loops, which are unrolled -/
partial def joins (R : Nat) (entry : List Nat) : List Nat := Id.run do
  let mut preds : HashMap Nat (List Nat) := {}
  let mut seen : HashMap Nat Unit := {}
  let mut todo := entry.map fun e => (e, e)
  while !todo.isEmpty do
    match todo with
    | [] => pure ()
    | (f, pc) :: rest =>
      todo := rest
      let ps := preds[pc]?.getD []
      if !ps.contains f then preds := preds.insert pc (f :: ps)
      if !seen.contains pc then
        seen := seen.insert pc ()
        match decode (romb R) pc with
        | none => pure ()
        | some (i, nx) =>
          -- predecessor 0 = a call (contexts differ), not counted
          let suc : List (Nat × Nat) := match i with
            | .jp n => [(pc, n)] | .jpc _ n => [(pc, n), (pc, nx)] | .djnz n => [(pc, n), (pc, nx)] | .jpr _ => [] | .ret => [] | .retc _ => [(pc, nx)]
            | .call n => if n == 0x28 then
                (0, n) :: (((List.range 24).map fun k => romb R (nx + 2 * k) + 256 * romb R (nx + 2 * k + 1)).filter (fun a => a > 0x100 && a < 0x3FF0)).map fun a => (0, a)
              else [(0, n), (pc, nx), (1, nx)]
            | .callc _ n => [(0, n), (pc, nx), (1, nx)] | _ => [(pc, nx)]
          todo := suc ++ todo
  let unroll (p : Nat) : Bool := (0x2372 ≤ p && p ≤ 0x2399) || (0x28 ≤ p && p ≤ 0x56) || (0x514 ≤ p && p ≤ 0x51B) || (0x2E3 ≤ p && p ≤ 0x2F8) || (0x30A0 ≤ p && p ≤ 0x30BA)
  return preds.toList.filterMap fun (p, l) => if (l.filter (· != 0)).length ≥ 2 && seen.contains p && !unroll p || p == 0x2371 || p == 0x239A || p == 0x2F9 || p == 0x2C4 || p == 0x2376 then some p else none

def top20 : File V := ⟨.top, .top, .top, .top, .top, .top, .top, .top, .top, .top, .top, ⟨0,1,0,none⟩, ⟨0,1,0,none⟩, ⟨0,1,0,none⟩, ⟨0,1,0,none⟩, ⟨0,1,0,none⟩, ⟨0,1,0,none⟩, ⟨0,0x28,0,none⟩, .top, .top⟩

def loadG : IO (Array Cell) := do
  let mut g : Array Cell := Array.replicate 0x1800 ⟨0, 255, 0⟩
  for line in ← IO.FS.lines "../private/ranges.txt" do
    match (line.splitOn " ").map String.toNat? with
    | some a :: some lo :: some hi :: _ => g := g.set! (a - 0x6000) ⟨lo, hi, 0⟩
    | _ => pure ()
  for a in [0x6B00:0x6C00] do g := g.set! (a - 0x6000) ⟨0, 255, 0⟩
  return g

def fixpoint (R : Nat) (d : Drive) (seeds : List AS) (maxPass : Nat) (cap : Nat := 200000) : GM Unit := do
  for pass in [0:maxPass] do
    modify fun s => { s with nodes := {}, work := [], widened := false, errs := {}, steps := 0, T := table s.g }
    for s in seeds do addNode s
    let mut go := true
    while go do
      let st ← get
      match st.work with
      | [] => go := false
      | k :: w =>
        set { st with work := w }
        match st.nodes[k]? with
        | some s => modify (fun st => { st with start := st.steps, cur := s.pc }); explore R d true 3000 s
        | none => pure ()
        if (← get).steps > cap then
          let mut m : HashMap Nat Nat := {}
          for (k, _) in (← get).nodes.toList do m := m.insert k.head! ((m[k.head!]?.getD 0) + 1)
          let top := (m.toList.toArray.qsort (fun a b => a.2 > b.2)).toList.take 12
          IO.println s!"too many steps; states per address: {top.map fun p => (hx4 p.1, p.2)}"; go := false
    let st ← get
    IO.println s!"pass {pass}: {st.nodes.size} states, {st.steps} steps, widened {st.widened}, {st.errs.size} errors"
    for (e, n) in st.errs.toList.take 25 do IO.println s!"    {n}x {e}"
    if !st.widened then return

partial def showE : E → String
  | .k n => hex n
  | .v a => s!"[{hx4 a}]"
  | .rd h l => s!"M({showE h},{showE l})"
  | .o1 o x => s!"{(repr o).pretty.replace "DK.O1." ""}({showE x})"
  | .o2 o x y => s!"{(repr o).pretty.replace "DK.O2." ""}({showE x},{showE y})"
  | .o3 o x y z => s!"{(repr o).pretty.replace "DK.O3." ""}({showE x},{showE y},{showE z})"
def showVE (v : V) : String := if isK v then hex v.lo else match v.e with | some e => showE e | none => s!"?{hex v.lo}-{hex v.hi}"

def showC (c : C) : String := if c.lo == c.hi then s!"{showE c.e}={hex c.lo}" else s!"{showE c.e}∈{hex c.lo}-{hex c.hi}"
/-- all paths from `s` to `stops`, with their conditions -/
partial def paths (R T : Nat) (d0 d : Drive) (stops : List Nat) (n : Nat) (cs : List C) (s : AS) : IO (List (List C × AS)) := do
  if stops.contains s.pc || s.pc == goal || ended T s then
    if (← IO.getEnv "LIVE").isSome then IO.println s!"LEAF {hx4 s.pc} {cs.length} {s.sto.length}: {String.intercalate " & " (cs.reverse.map showC)}"; (← IO.getStdout).flush
    return [(cs, s)]
  if n == 0 then IO.println s!"too long at {showA s}"; return []
  match pieces d s with
  | p :: q :: l => return (← (p :: q :: l).mapM fun r => paths R T d0 { d with cuts := .nil } stops n (r.1 ++ cs) r.2).flatten
  | _ =>
  match astep R T s with
  | some l => return (← l.mapM fun r => paths R T d0 d0 stops (n - 1) (r.1 ++ cs) r.2).flatten
  | none =>
    let w := match code (romb R) s.pc with
      | some c => match diag R T c.1 { s with pc := c.2 } with
        | .widen a a' lo hi => s!"write {hx4 a}..{hx4 a'} {hex lo}-{hex hi}"
        | .other m => m
      | none => "no instruction"
    IO.println s!"STUCK {w} at {showA s}"; return []

def sorted (l : List Nat) : List Nat := (l.toArray.qsort (· < ·)).toList.eraseDups

/-! ### The segments of one interrupt -/
/-- cells followed exactly -/
def tracked : List Nat := [0x6200, 0x6203, 0x6204, 0x6205, 0x6206, 0x620C, 0x620E, 0x620F, 0x6210, 0x6211, 0x6212, 0x6213, 0x6214, 0x6215, 0x6216,
  0x621A, 0x621B, 0x621C, 0x621E, 0x621F, 0x6220, 0x6221, 0x6222] ++ List.range' 0x6290 10 ++ [0x62B0, 0x62B1, 0x62B2, 0x62B3, 0x62B4, 0x6386, 0x6387]

/-- the hammers: held, just taken, and the two objects (there, in hand, x, y, sizes) -/
def owned2 : List Nat := [0x6217, 0x6218] ++ [0x6680, 0x6690].flatMap fun b => [b, b + 1, b + 3, b + 5, b + 9, b + 10]
/-- the three picture cells of each of the 8 rivets, as 1A95 computes them -/
def rivetTiles : List Nat := (List.range 8).flatMap fun k => let a := 0x7400 + (if k % 2 == 1 then 0x12B else 0x2CB) + 5 * (k / 2); [a - 1, a, a + 1]
/-- the picture below the score lines, as tiles: row `r`, counted from the top, is address 7400 + r modulo 32 -/
def screenCells : List Nat := (List.range 1024).filterMap fun i => if i % 32 ≥ 8 then some (0x7400 + i) else none
/-- the objects of the two hazard squares beside Kong -/
def squareCells : List Nat := List.range' 0x64A0 64

structure Seg where
  name : String
  pc : Nat
  stk : List Nat
  exits : List Nat
  exact : Bool := false
  masked : Bool := true
  extra : List (Nat × Nat) := []     -- classes that differ
  saved : Bool := true
  over : List (Nat × Cell) := []     -- ranges of cells that belong to this segment only (phases of the bonus life)
  more : List AS := []     -- further start states
  hits : Nat := 0   -- 1: the record of a hammer hit is followed, and empty at the start; 2: also the other cases

def gh (i lo hi : Nat) : V := ⟨lo, hi, 0, some (.v (0x10000 + i))⟩
def ghosts : File V := ⟨gh 0 0 255, gh 1 0 255, gh 2 0 255, gh 3 0 255, gh 4 0 255, gh 5 0 255, gh 6 0 255, gh 7 0 255, gh 8 0 255, gh 9 0 255, gh 10 0 255,
  gh 11 0 1, gh 12 0 1, gh 13 0 1, gh 14 0 1, gh 15 0 1, gh 16 0 1, gh 17 0 0x28, .top, .top⟩
/-- the registers saved by the handler, top of stack first, and the return address -/
def savedStk : List V := let f := ghosts
  [f.yl, f.yh, f.xl, f.xh, f.l, f.h, f.e, f.d, f.c, f.b, xF.av f, f.a, gh 18 0 255, gh 19 0 255]

/-- what is known about the two hammers when the enemies are tested against them: not in hand, or in hand upright at Y >= 5A, or down at Y >= 6A -/
def hamCases : List (List (Nat × Cell)) :=
  let h (b : Nat) : List (List (Nat × Cell)) := [[(b + 1, ⟨0, 0, 3⟩)], [(b + 1, ⟨1, 1, 3⟩), (b + 5, ⟨0x5A, 255, 3⟩), (b + 10, ⟨3, 3, 3⟩)], [(b + 1, ⟨1, 1, 3⟩), (b + 5, ⟨0x6A, 255, 3⟩), (b + 10, ⟨6, 6, 3⟩)]]
  (h 0x6680).flatMap fun x => (h 0x6690).map fun y => x ++ y
/-- Jumpman touches one of the two squares: |X - 73| < 12 or |X - 8D| < 12, and |Y - 50| < 14 -/
def squareCases : List (List (Nat × Cell)) :=
  [(0x68, 0x72), (0x73, 0x7E), (0x82, 0x8C), (0x8D, 0x98)].flatMap fun x => [(0x43, 0x4F), (0x50, 0x5D)].map fun y => [(0x6203, ⟨x.1, x.2, 3⟩), (0x6205, ⟨y.1, y.2, 3⟩)]

def segs0 : List Seg := [
  { name := "H", pc := 0x66, stk := [], exits := [0x197A], saved := false },
  { name := "P", pc := 0x197A, stk := [0xD2, 0], exits := [0x1AC3, 0x00D2], hits := 2 },
  { name := "J", pc := 0x1AC3, stk := [0x83, 0x19, 0xD2, 0], exits := [0x1983, 0x2853, 0x1DA6], exact := true },
  { name := "K1", pc := 0x2853, stk := [0x23, 0x1C, 0x83, 0x19, 0xD2, 0], exits := [0x1C23] },
  { name := "J1", pc := 0x1C23, stk := [0x83, 0x19, 0xD2, 0], exits := [0x1983, 0x1DA6], exact := true },
  { name := "K3", pc := 0x1DA6, stk := [0x83, 0x19, 0xD2, 0], exits := [0x1983] },
  { name := "E1", pc := 0x1983, stk := [0xD2, 0], exits := [0x1998], extra := [(0x63C8, 1), (0x63C9, 1), (0x63A2, 1)] },
  -- the hammer in hand (2ED4), rivets, falling off an edge
  { name := "R", pc := 0x1998, stk := [0xD2, 0], exits := [0x19A7], exact := true },
  { name := "E2", pc := 0x19A7, stk := [0xD2, 0], exits := [0x19B3] },
  -- enemies against Jumpman: in general, and when he touches one of the two squares
  { name := "S", pc := 0x19B3, stk := [0xD2, 0], exits := [0x19B6], extra := [(0x6200, 1), (0x63B9, 1)] },
  { name := "X", pc := 0x19B9, stk := [0xD2, 0], exits := [0x00D2], exact := true },
  { name := "F", pc := 0x00D2, stk := [], exits := [0x00DE] },
  -- the main loop in three phases: before the bonus life (622D = 0, at most 6 lives, ends where it is given), between 0378 and 037B
  -- (622D = 1, the life not counted yet), and after it (622D = 1, at most 7 lives)
  { name := "MA", pc := 0x02BD, stk := [], exits := [0x0375], masked := false, saved := false, over := [(0x622D, ⟨0, 0, 0⟩), (0x6228, ⟨1, 6, 0⟩)] },
  { name := "MB", pc := 0x0378, stk := [], exits := [0x037B], masked := false, saved := false, over := [(0x622D, ⟨1, 1, 0⟩), (0x6228, ⟨1, 6, 0⟩)] },
  { name := "MC", pc := 0x02BD, stk := [], exits := [], masked := false, saved := false, over := [(0x622D, ⟨1, 1, 0⟩), (0x6228, ⟨1, 7, 0⟩)],
    more := [{ pc := 0x37C, sto := [], f := { top20 with a := V.k 1 }, stk := [V.k 0xCD, V.k 2] }] }]

/-- enemies against Jumpman when he touches a square (D0..D7), and enemies against the hammer (G0..G8) -/
def segs : List Seg := segs0 ++
  squareCases.zipIdx.map (fun c => { name := s!"D{c.2}", pc := 0x19B3, stk := [0xD2, 0], exits := [0x19B6], extra := [(0x6200, 1), (0x63B9, 1)], over := c.1 }) ++
  hamCases.zipIdx.map (fun c => { name := s!"G{c.2}", pc := 0x19B6, stk := [0xD2, 0], exits := [0x19B9], extra := [(0x63B9, 1)], hits := 1, over := c.1 })

def Seg.cls (s : Seg) (g : Array Cell) : Array Cell := Id.run do
  let mut g := g
  let w := if s.exact then 1 else 3
  for a in tracked ++ owned2 ++ rivetTiles do g := g.set! (a - 0x6000) { g[a - 0x6000]! with c := w }
  -- 2ED4 keeps the distance between hammer and Jumpman in these four cells
  if s.exact && s.name != "X" then for a in [0x668E, 0x668F, 0x669E, 0x669F] do g := g.set! (a - 0x6000) { g[a - 0x6000]! with c := 1 }
  if s.exact then for a in [0x7400:0x7800] do if !rivetTiles.contains a then g := g.set! (a - 0x6000) { g[a - 0x6000]! with c := 2 }
  if !s.exact then for a in screenCells ++ squareCells do g := g.set! (a - 0x6000) { g[a - 0x6000]! with c := 3 }
  if s.masked then for a in [0x600A, maskCell] do g := g.set! (a - 0x6000) { g[a - 0x6000]! with c := 1 }
  for a in [0x6345, 0x6350, 0x6351, 0x6352, 0x6353, 0x6354] do g := g.set! (a - 0x6000) { g[a - 0x6000]! with c := if s.hits == 0 then 3 else 1 }
  if s.masked then for a in [0x6228, 0x622D] do g := g.set! (a - 0x6000) { g[a - 0x6000]! with c := 3 }
  for (a, c) in s.over do g := g.set! (a - 0x6000) c
  for (a, c) in s.extra do g := g.set! (a - 0x6000) { g[a - 0x6000]! with c := c }
  return g

/-- possible records of a hammer hit: nothing, or enemy `7 - n` of the list at 6400 -/
def hitCases : List Sto :=
  let r (n : V) (k : Nat) : Sto := [(0x6354, n), (0x6353, .k 0x20), (0x6352, .k 0x64), (0x6351, .k 0), (0x6345, .k k), (0x6350, .k 1)]
  [(0x6350, .k 0), (0x6345, .k 0)] :: ((List.range 5).map fun n => r (.k n) 0) ++ [r ⟨0, 4, 0, none⟩ 1, r ⟨0, 4, 0, none⟩ 2]
def Seg.entries (s : Seg) : List AS :=
  let e : AS := { pc := s.pc, sto := if s.masked && s.pc != 0x66 then [(maskCell, .k 0)] else []
                  f := if s.pc == 0x66 then ghosts else if s.pc == 0x378 then { top20 with a := V.k 1 } else if s.pc == 0x1C23 then { top20 with a := ⟨0, 7, 0, none⟩ } else top20
                  stk := if s.pc == 0x66 then [gh 18 0 255, gh 19 0 255] else if s.pc == 0x378 then [V.k 0xCD, V.k 2] else s.stk.map V.k ++ (if s.saved then savedStk else []) }
  (if s.hits == 0 then [[]] else hitCases.take (if s.hits == 1 then 1 else 8)).map (fun h => { e with sto := h ++ e.sto }) ++
    s.more

def mergeBack (old new : Array Cell) : Array Cell := Array.ofFn (n := 0x1800) fun i => { old[i]! with lo := new[i]!.lo, hi := new[i]!.hi }

def runSeg (R : Nat) (js : List Nat) (s : Seg) (g : Array Cell) (pass : Nat) (log : Bool) : IO (Array Cell × Bool × GS) := do
  let g1 := s.cls g
  let stop := (if s.exact then s.exits else js ++ s.exits).foldl (fun a p => a ||| 1 <<< p) 0
  let d : Drive := { stop := stop, cuts := .nil, masked := s.masked }
  let act : GM Unit := do
    for e in s.entries do addNode e
    let mut go := true
    while go do
      let st ← get
      match st.work with
      | [] => go := false
      | k :: w =>
        set { st with work := w }
        match st.nodes[k]? with
        | some n => if !(s.exits.contains n.pc) then
            modify (fun st => { st with start := st.steps, cur := n.pc }); explore R d true 3000 n
            modify (fun st => { st with cost := st.cost.insert k ((st.cost[k]?.getD 0) + (st.steps - st.start)) })
        | none => pure ()
        if (← get).steps > 400000 then
          let mut m : HashMap Nat Nat := {}
          for (k, _) in (← get).nodes.toList do m := m.insert k.head! ((m[k.head!]?.getD 0) + 1)
          let top := (m.toList.toArray.qsort (fun a b => a.2 > b.2)).toList.take 12
          IO.println s!"too many steps; states per address: {top.map fun p => (hx4 p.1, p.2)}"; go := false
  let (_, st) ← act.run { g := g1, T := table g1, log := log, jump := pass ≥ 3 }
  let ex := (st.nodes.toList.filter fun (_, n) => s.exits.contains n.pc).map fun ((_, n) : List Nat × AS) =>
    let l := (n.sto.filter fun (p : Nat × V) => p.1 != maskCell).map fun (p : Nat × V) => (hx4 p.1, showV p.2)
    s!"{hx4 n.pc} {l}"
  IO.println s!"{pass} {s.name}: {st.nodes.size} states, {st.steps} steps, widened {st.widened}, exits {ex.eraseDups}, {st.errs.size} errors"
  for (e, n) in st.errs.toList.take 4 do IO.println s!"    {n}x {e}"
  -- the ranges of `over` stay with their segment
  return (s.over.foldl (fun h p => h.set! (p.1 - 0x6000) g[p.1 - 0x6000]!) (mergeBack g st.g), st.widened, st)

/-! ### Writing a certificate (read by DK/Cert.lean) -/
def wV (v : V) : List Nat := [v.lo, v.hi, v.z] ++ match v.e with | some (.k n) => [1, n] | some (.v a) => [2, a] | some e => if e.beq pswE then [3] else [0] | none => [0]
def wA (s : AS) : List Nat :=
  let f := s.f
  [s.pc] ++ [f.a, f.b, f.c, f.d, f.e, f.h, f.l, f.xh, f.xl, f.yh, f.yl, f.sf, f.zf, f.hf, f.pf, f.nf, f.cy, f.xf, f.t, f.u].flatMap wV ++
    [s.stk.length] ++ s.stk.flatMap wV ++ [s.sto.length] ++ s.sto.flatMap fun p => p.1 :: wV p.2
def regNo (r : DK.R) : Nat := ([.a, .b, .c, .d, .e, .h, .l] : List DK.R).idxOf r
def ctOf {α} [Inhabited α] (l : Array (Nat × α)) (i j : Nat) : Nat → CT α
  | 0 => .nil
  | n + 1 => if i ≥ j then .nil else let m := (i + j) / 2; let p := l.getD m default; .node (ctOf l i m n) p.1 p.2 (ctOf l (m + 1) j n)
/-- also checks the certificate with the compiled checker, and says which state fails -/
def writeCert (R : Nat) (js : List Nat) (s : Seg) (st : GS) : IO Unit := do
  let stop := (if s.exact then s.exits else js ++ s.exits).foldl (fun a p => a ||| 1 <<< p) 0
  let cs := ((st.cutPcs.toList.map (·.1)).toArray.qsort (· < ·)).toList.filterMap fun pc => (cutAt R pc).map fun c => (pc, c)
  let ns := ((st.nodes.toList.map (·.2)).toArray.qsort (fun a b => a.pc < b.pc)).toList
  let gs := ns.foldr (fun A acc => match acc with | (p, l) :: r => if p == A.pc then (p, A :: l) :: r else (A.pc, [A]) :: acc | [] => [(A.pc, [A])]) ([] : List (Nat × List AS))
  let toks := [st.T, stop, if s.masked then 1 else 0, s.exits.length] ++ s.exits ++ [cs.length] ++ (cs.flatMap fun (pc, q, l) => [pc, regNo q, l.length] ++ l) ++
    [gs.length] ++ gs.flatMap fun (p, l) => [p, l.length] ++ l.flatMap wA
  IO.FS.createDirAll "../private/cert"
  IO.FS.writeFile s!"../private/cert/{s.name}.txt" (" ".intercalate (toks.map toString))
  let c : Cert := { T := st.T, d := { stop := stop, cuts := ctOf cs.toArray 0 cs.length 20, masked := s.masked }, ex := s.exits, ns := ctOf gs.toArray 0 gs.length 20 }
  let bad := if s.exact then [] else ns.filter fun A => !c.node R 3000 A
  IO.println s!"  certificate {s.name}: {ns.length} states at {gs.length} addresses, {cs.length} cut points, {bad.length} fail the checker"
  for A in bad.take 3 do IO.println s!"    {showA A}"
  -- steps per address, for splitting the kernel check
  IO.FS.writeFile s!"../private/cert/{s.name}.cost" (" ".intercalate (ns.map fun A => toString (st.cost[key A]?.getD 0)))

/-! ### Size of the exact pieces: states merged when address, registers, stack and written cells are the same as formulas -/
structure CS where
  memo : HashMap String Nat := {}
  leaves : HashMap String Nat := {}   -- different exit states, with their address
  stuck : HashMap String Nat := {}
  pcs : HashMap Nat Nat := {}
  used : HashMap Nat (DK.R × List Nat) := {}
def fullKey (s : AS) : String :=
  let f := s.f
  let v (x : V) : String := showVE x ++ (if x.e.isSome then s!"/{x.lo}-{x.hi}/{x.z}" else s!"/{x.z}")
  s!"{s.pc}|" ++ ",".intercalate (([f.a, f.b, f.c, f.d, f.e, f.h, f.l, f.xh, f.xl, f.yh, f.yl, f.sf, f.zf, f.hf, f.pf, f.nf, f.cy, f.xf, f.t, f.u] ++ s.stk).map v) ++ "|" ++
    ",".intercalate (((s.sto.toArray.qsort (fun a b => a.1 < b.1)).toList).map fun p => s!"{p.1}:{v p.2}")
/-- in the exact pieces also: E before the addition at 3007.  Below E1 the sum stays inside the screen memory, and the tile read there gets an exact formula. -/
def cutAtX (R pc : Nat) : Option (DK.R × List Nat) := if pc == 0x3007 then some (.e, [0xE1]) else if pc == 0x2ABF then some (.h, [0x74]) else cutAt R pc
/-- number of paths from `s` to the exits; `cap`: most states to look at -/
partial def countP (R T : Nat) (ex : List Nat) (cap : Nat) (first : Bool) (s : AS) : StateT CS IO Nat := do
  let k := fullKey s
  if !first && ex.contains s.pc then modify (fun c => { c with leaves := c.leaves.insert k s.pc }); return 1
  if ended T s then return 0
  match (← get).memo[k]? with
  | some n => return n
  | none =>
  if (← get).memo.size ≥ cap then return 0
  modify fun c => { c with memo := c.memo.insert k 0, pcs := c.pcs.insert s.pc ((c.pcs[s.pc]?.getD 0) + 1) }
  if let some c := cutAtX R s.pc then modify fun x => { x with used := x.used.insert s.pc c }
  let ps := match cutAtX R s.pc with
    | some (q, l) => ((cutV (s.f.get q) l).filter (keepP (s.f.get q).z)).map fun w => { s with f := s.f.put w q }
    | none => [s]
  let mut n := 0
  for p in ps do
    match astep R T p with
    | some l => for r in l do n := n + (← countP R T ex cap false r.2)
    | none =>
      let w := match code (romb R) p.pc with
        | some c => match diag R T c.1 { p with pc := c.2 } with | .widen a a' lo hi => s!"write {hx4 a}..{hx4 a'} {hex lo}-{hex hi}" | .other m => m
        | none => "no instruction"
      modify fun c => let k := s!"{hx4 p.pc} {w}"; { c with stuck := c.stuck.insert k ((c.stuck[k]?.getD 0) + 1) }
  modify fun c => { c with memo := c.memo.insert k n }
  return n
/-- the exact pieces after the cuts: name, table, start, return addresses on the stack (above 1983 or 00D2), known registers, exits.
Registers that are not named may hold anything.  `rep`: the same piece is used from several places, with the return address given. -/
structure Cut where
  name : String
  tab : String
  pc : Nat
  stk : List Nat := []
  f : File V := top20
  exits : List Nat
def fIX : File V := { top20 with xh := V.k 0x62, xl := V.k 0 }
def bitV : V := ⟨0, 1, 0, none⟩
/-- at the end of the loop over the two hammers: IX already points to the next one -/
def hamF (b : Nat) : File V := { top20 with b := V.k b, xh := V.k 0x66, xl := V.k 0x90, yh := V.k 0x62, yl := V.k 0, h := V.k 4, l := V.k 8, d := V.k 0, e := V.k 0x10 }
def hamStk : List Nat := [0x80, 0x66, 0x8B, 0x29, 0x5A, 0x29, 0x37, 0x1C]
def cutsJR : List Cut := [
  ⟨"J1a what to do", "J", 0x1AC3, [], top20, [0x1BB2, 0x236E, 0x1B38, 0x1C8F, 0x1CAB, 0x1983, 0x1DA6]⟩,
  ⟨"J1b ladder search", "J", 0x236E, [0x16, 0x1B], { top20 with a := { gh 20 3 0xFB with z := 4 }, d := gh 21 0 255, b := V.k 0, c := V.k 0x15 }, [0x1B16, 0x1983]⟩,
  ⟨"J1c after the search", "J", 0x1B16, [], { top20 with a := ⟨0, 255, 0, none⟩, c := ⟨0, 0x15, 0, none⟩ }, [0x1B38, 0x1B45, 0x1983]⟩,
  ⟨"J2 on a ladder", "J", 0x1B38, [], top20, [0x1B45, 0x1CF2, 0x1D03, 0x1983]⟩, ⟨"J3 at a ladder", "J", 0x1B45, [], top20, [0x1D03, 0x1983]⟩,
  ⟨"J4 right", "J", 0x1C8F, [], top20, [0x1DA6]⟩, ⟨"J5 left", "J", 0x1CAB, [], top20, [0x1DA6]⟩,
  ⟨"J6 ladder down", "J", 0x1CF2, [], top20, [0x1DA6, 0x1983]⟩, ⟨"J7 ladder up", "J", 0x1D03, [], top20, [0x1DA6, 0x1983]⟩,
  ⟨"Jb1 first step", "J", 0x1BB2, [], top20, [0x1BC5]⟩, ⟨"Jb2 walls", "J", 0x1BC5, [], fIX, [0x1BEC, 0x1C05]⟩, ⟨"Jb3 second step", "J", 0x1BEC, [], fIX, [0x1C05]⟩,
  ⟨"Jc1 left foot", "J", 0x1C05, [], top20, [0x2B9B]⟩,
  ⟨"Jc2a tile probe, read", "J", 0x2B9B, [0x62, 0x2B, 0x23, 0x2B, 0x08, 0x1C], fIX, [0x2BA1]⟩,
  ⟨"Jc2b tile probe, result", "J", 0x2BA1, [0x62, 0x2B, 0x23, 0x2B, 0x08, 0x1C], { fIX with h := ⟨0x74, 0x77, 0, none⟩ }, [0x2B62, 0x1C08]⟩,
  ⟨"Jc3 right foot", "J", 0x2B62, [0x23, 0x2B, 0x08, 0x1C], { fIX with a := ⟨0, 2, 0, none⟩ }, [0x2B9B, 0x1C08]⟩,
  ⟨"Jc4a second probe, read", "J", 0x2B9B, [0x6F, 0x2B, 0x23, 0x2B, 0x08, 0x1C], fIX, [0x2BA1]⟩,
  ⟨"Jc4b second probe, result", "J", 0x2BA1, [0x6F, 0x2B, 0x23, 0x2B, 0x08, 0x1C], { fIX with h := ⟨0x74, 0x77, 0, none⟩ }, [0x2B6F, 0x1C08]⟩,
  ⟨"Jc5 side", "J", 0x2B6F, [0x23, 0x2B, 0x08, 0x1C], { fIX with a := ⟨0, 2, 0, none⟩, b := bitV }, [0x1C08]⟩,
  ⟨"Jd1 outcome", "J", 0x1C08, [], { top20 with a := bitV, b := bitV }, [0x2853, 0x2954, 0x1C37, 0x1DA6]⟩,
  ⟨"Jd2a hammer 1", "J", 0x2954, [0x37, 0x1C], top20, [0x294E, 0x295A]⟩,
  ⟨"Jd2b hammer 2", "J", 0x294E, hamStk, hamF 2, [0x294E, 0x295A]⟩, ⟨"Jd2c no hammer", "J", 0x294E, hamStk, { hamF 1 with xl := V.k 0xA0 }, [0x295A]⟩,
  ⟨"Jd2d taken or not", "J", 0x295A, [0x37, 0x1C], { top20 with a := ⟨0, 1, 0, none⟩, xh := V.k 0x66, xl := V.k 0x80, b := ⟨0, 2, 0, none⟩ }, [0x1C37]⟩, ⟨"Jj after the test 2853", "J1", 0x1C23, [], { top20 with a := ⟨0, 7, 0, none⟩ }, [0x1C37, 0x1DA6]⟩, ⟨"Jd3 after it", "J", 0x1C37, [], top20, [0x1DA6]⟩,
  ⟨"Ra hammer 2ED4", "R", 0x1998, [], top20, [0x199B]⟩, ⟨"Rb 2207", "R", 0x199B, [], top20, [0x199E]⟩, ⟨"Rc1 rivet column", "R", 0x199E, [], top20, [0x1A7B, 0x19A1]⟩, ⟨"Rc2 rivet taken", "R", 0x1A7B, [0xA1, 0x19], { top20 with b := ⟨0, 7, 0, none⟩ }, [0x19A1]⟩,
  ⟨"Rd edge 2A85", "R", 0x19A1, [], top20, [0x19A4]⟩, ⟨"Re start of a fall 1F46", "R", 0x19A4, [], top20, [0x19A7]⟩]
def countMain (R : Nat) (cap : Nat) (names : List String) : IO Unit := do
  if names.head? == some "dump" then
    for q in cutsJR do
      let st := q.stk ++ (if q.tab != "R" then [0x83, 0x19] else []) ++ [0xD2, 0]
      let rs := [q.f.a, q.f.b, q.f.c, q.f.d, q.f.e, q.f.h, q.f.l, q.f.xh, q.f.xl, q.f.yh, q.f.yl]
      let T := (((← IO.FS.readFile s!"../private/cert/{q.tab}.txt").splitOn " ").head?.bind String.toNat?).getD 0
      let e : AS := { pc := q.pc, f := q.f, sto := [(maskCell, .k 0)], stk := st.map V.k ++ savedStk }
      let (_, c) ← (countP R T q.exits cap true e).run {}
      let us := (c.used.toList.toArray.qsort (fun a b => a.1 < b.1)).toList
      let rn (r : DK.R) : String := ((toString (repr r)).splitOn ".").getLast!
      IO.println s!"CUT {q.name.replace " " "_"} {q.pc} {st.length} {" ".intercalate (st.map toString)} {q.exits.length} {" ".intercalate (q.exits.map toString)} {" ".intercalate (rs.map fun v => s!"{v.lo} {v.hi} {v.z}")}"
      if names.length > 1 && q.name.startsWith (names.getD 1 "") then
        let tg (i : Nat) (v : V) : V := { v with e := some (.v (0x10014 + i)) }
        let f := q.f
        let f : File V := { f with a := tg 0 f.a, b := tg 1 f.b, c := tg 2 f.c, d := tg 3 f.d, e := tg 4 f.e, h := tg 5 f.h, l := tg 6 f.l, xh := tg 7 f.xh, xl := tg 8 f.xl, yh := tg 9 f.yh, yl := tg 10 f.yl }
        let mk (l : List (Nat × DK.R × List Nat)) : CT (DK.R × List Nat) := l.foldl (fun t p => .node t p.1 p.2 .nil) .nil
        let stop := q.exits.foldl (fun m x => m ||| 1 <<< x) 0
        for (w, e') in [("plain", e), ("tagged", { e with f := f })] do
          for (w', us') in [("splits", us), ("none", [])] do
            let r := ([50,100,200,400,800,1600,4000,8000].filter fun k => (DK.go R T { stop, cuts := mk us', masked := true } k e').isSome)
            IO.println s!"  go {w} {w'}: first fuel that gives a tree {r.head?}"
      IO.println s!"#SPLIT {" ".intercalate (us.map fun (pc, r, l) => s!"{pc}:{rn r}:{",".intercalate (l.map toString)}")}"
    return
  if names.head? == some "show" then
    let nm := names.getD 1 ""; let pc := ((names[2]?).bind String.toNat?).getD 0
    for q in cutsJR do
      if q.name.startsWith nm then
        let T := (((← IO.FS.readFile s!"../private/cert/{q.tab}.txt").splitOn " ").head?.bind String.toNat?).getD 0
        let e : AS := { pc := q.pc, f := q.f, sto := [(maskCell, .k 0)], stk := (q.stk ++ (if q.tab != "R" then [0x83, 0x19] else []) ++ [0xD2, 0]).map V.k ++ savedStk }
        let (_, c) ← (countP R T q.exits cap true e).run {}
        IO.println s!"{(c.pcs.toList.toArray.qsort fun a b => a.2 > b.2).toList.take 12 |>.map fun p => (hx4 p.1, p.2)}"
        let l := (c.memo.toList.filter fun p => p.1.startsWith s!"{pc}|").map (·.1)
        for k in l.take 6 do IO.println k
    return
  if names == ["cuts"] then
    for q in cutsJR do
      let (nm, tn, ex) := (q.name, q.tab, q.exits)
      let T := (((← IO.FS.readFile s!"../private/cert/{tn}.txt").splitOn " ").head?.bind String.toNat?).getD 0
      let T := [0x620B, 0x6219, 0x6395].foldl (fun T a => let sh := 24 * (a - 0x6000); T - ((T >>> sh) % 2 ^ 24) <<< sh + 0xFF00 <<< sh) T
      let tg (i : Nat) (v : V) : V := { v with e := some (.v (0x10014 + i)) }
      let f := q.f
      let f : File V := { f with a := tg 0 f.a, b := tg 1 f.b, c := tg 2 f.c, d := tg 3 f.d, e := tg 4 f.e, h := tg 5 f.h, l := tg 6 f.l, xh := tg 7 f.xh, xl := tg 8 f.xl, yh := tg 9 f.yh, yl := tg 10 f.yl }
      let e : AS := { pc := q.pc, f := f, sto := [(maskCell, .k 0)], stk := (q.stk ++ (if tn != "R" then [0x83, 0x19] else []) ++ [0xD2, 0]).map V.k ++ savedStk }
      let (n, c) ← (countP R T ex cap true e).run {}
      IO.println s!"{nm}: {n} paths, {c.memo.size} merged states{if c.memo.size ≥ cap then " (LIMIT REACHED, count incomplete)" else ""}, {c.leaves.size} exit states {ex.map fun x => (hx4 x, (c.leaves.toList.filter fun p => p.2 == x).length)}"
      if n > 2000 then IO.println s!"    states per address: {((c.pcs.toList.toArray.qsort fun a b => a.2 > b.2).toList.take 10).map fun p => (hx4 p.1, p.2)}"
      for (k, m) in (c.stuck.toList.toArray.qsort (fun a b => a.2 > b.2)).toList.take 6 do IO.println s!"    STUCK {m}x {k}"
      (← IO.getStdout).flush
    return
  for s in segs do
    if names.contains s.name then
      let T := (((← IO.FS.readFile s!"../private/cert/{s.name}.txt").splitOn " ").head?.bind String.toNat?).getD 0
      -- cells for which the table knows more than the formulas (Jumpman's x at the last step, 621A = 0 on a ladder, hammer length): any value here
      let T := [0x620B, 0x6219, 0x6395].foldl (fun T a => let sh := 24 * (a - 0x6000); T - ((T >>> sh) % 2 ^ 24) <<< sh + 0xFF00 <<< sh) T
      for e in s.entries do
        let (n, c) ← (countP R T s.exits cap true e).run {}
        IO.println s!"{s.name} from {hx4 e.pc}: {n} paths, {c.memo.size} merged states at {c.pcs.size} addresses{if c.memo.size ≥ cap then " (LIMIT REACHED, count incomplete)" else ""}, {c.leaves.size} different exit states"
        for x in s.exits do IO.println s!"    exit {hx4 x}: {(c.leaves.toList.filter fun p => p.2 == x).length} states"
        IO.println s!"    states per address: {((c.pcs.toList.toArray.qsort fun a b => a.2 > b.2).toList.take 14).map fun p => (hx4 p.1, p.2)}"
        for (k, m) in (c.stuck.toList.toArray.qsort (fun a b => a.2 > b.2)).toList.take 12 do IO.println s!"    STUCK {m}x {k}"
        (← IO.getStdout).flush

def main (args : List String) : IO UInt32 := do
  let R ← readRom
  if args.head? == some "count" then countMain R ((args[1]?.bind String.toNat?).getD 20000) (args.drop 2); return 0
  if (args.head?.bind String.toNat?).isNone || (args.drop 1).any fun a => !(segs.any fun s => s.name == a) then
    IO.eprintln "usage: gen PASSES [SEGMENT...] | gen count LIMIT SEGMENT...; nothing written"; return 2
  let mut g ← loadG
  let g0 := g
  for a in [0x6400:0x6B00] do g := g.set! (a - 0x6000) ⟨0, 255, 0⟩
  for a in [0x63C8, 0x63C9, 0x63A2] ++ tracked do g := g.set! (a - 0x6000) ⟨0, 255, 0⟩
  g := g.set! (0x6203 - 0x6000) ⟨8, 255, 0⟩
  for a in [0x60C0:0x6100] do g := g.set! (a - 0x6000) (if a % 2 == 0 then ⟨0, 0, 4⟩ else ⟨255, 255, 0⟩)
  g := g.set! (0x6344 - 0x6000) ⟨0x6A, 0x6A, 6⟩
  g := g.set! (0x60B0 - 0x6000) ⟨0xC0, 0xFE, 5⟩
  g := g.set! (0x60B1 - 0x6000) ⟨0xC0, 0xFE, 5⟩
  g := g.set! (0x600A - 0x6000) ⟨0x0C, 0x0C, 0⟩
  let c54 := g[0x354]!
  g := g.set! 0x354 { c54 with lo := 0, hi := max 4 c54.hi }
  g := g.set! (maskCell - 0x6000) ⟨1, 1, 0⟩
  for a in owned2 ++ rivetTiles do g := g.set! (a - 0x6000) ⟨0, 255, 0⟩
  -- step animation (above 4 the loop at 3031 would never end) and step counter
  for a in [0x6202, 0x620F] do g := g.set! (a - 0x6000) ⟨0, 4, 0⟩
  for a in squareCells do g := g.set! (a - 0x6000) g0[a - 0x6000]!
  IO.println s!"fixed cells that the emulator saw change: {(screenCells ++ squareCells).filterMap fun a => let c := g[a - 0x6000]!; if c.lo != c.hi && !rivetTiles.contains a then some (hx4 a, hex c.lo, hex c.hi) else none}"
  let js := joins R [0x66, 0x2BD]
  -- not fixed by the start of the level: coins and credits, player and cabinet, switch settings, both players' records, scores
  let w := ((← IO.getEnv "DKW").getD "0123456789ab").toList
  let wide (c : Char) (l : List Nat) (n : Nat) (g : Array Cell) : Array Cell := if w.contains c then l.foldl (fun g a => g.set! (a - 0x6000) ⟨0, n, 0⟩) g else g
  g := wide '0' [0x6020, 0x6021] 255 g
  g := wide '1' (List.range' 0x6027 0x59) 255 g
  g := wide 'b' [0x6008, 0x622E, 0x6207, 0x620B, 0x6219, 0x6395] 255 g
  g := wide 'b' [0x622C] 1 g
  g := wide 'b' [0x6342] 7 g   -- 1C27 stores what 2853 leaves in A: 0, 1, 3 or 7
  g := wide '2' (List.range' 0x60B2 14) 255 g
  g := wide '3' [0x600D] 1 g
  g := wide '4' [0x600E] 1 g
  g := wide '5' [0x600F] 1 g
  g := wide '6' [0x6026] 1 g
  g := wide '7' [0x6001, 0x6002] 255 g
  g := wide '8' [0x6003] 1 g
  g := wide '9' (List.range' 0x6022 4) 255 g
  g := wide 'a' ([0x6004, 0x6006] ++ List.range' 0x6012 6 ++ List.range' 0x601B 5) 255 g
  g := g.set! (0x622D - 0x6000) ⟨0, 1, 0⟩
  g := g.set! (0x6228 - 0x6000) ⟨1, 7, 0⟩
  let names := args.drop 1
  let mut closed := false
  for pass in [0:((args.head?.bind String.toNat?).getD 1)] do
    let mut any := false
    for s in segs do
      if (names.isEmpty || names.contains s.name) && (!s.exact || s.name == "X") then
        let (g', w, _) ← runSeg R js s g pass ((← IO.getEnv "DKLOG").isSome && pass ≥ 3)
        g := g'; any := any || w
    if !any then closed := true; break
  if closed then
    for s in segs do
      if names.isEmpty || names.contains s.name then
        if s.exact then
          -- no certificate: only the table and the start states, for the statement of the theorem
          let mut ns : HashMap (List Nat) AS := {}
          for e in s.entries do ns := ns.insert (key e) e
          writeCert R js s { g := g, T := table (s.cls g), nodes := ns }
          continue
        let (_, _, st) ← runSeg R js s g 99 false
        if st.errs.isEmpty && !st.widened then writeCert R js s st
  let mut out := ""
  for a in [0x6000:0x7800] do
    let c := g[a - 0x6000]!; let o := g0[a - 0x6000]!
    if (c.lo != o.lo || c.hi != o.hi) && !(0x6400 ≤ a && a < 0x6B00) then out := out ++ s!"{hx4 a}:{hex o.lo}-{hex o.hi}=>{hex c.lo}-{hex c.hi} "
  IO.println s!"changed ranges: {out}"
  -- the same tables as text, for the tests in C
  if closed then
    let mut t := #[]
    for s in segs do
      let h := s.cls g
      for a in [0x6000:0x7800] do if isCell a then t := t.push s!"T {s.name} {a} {h[a - 0x6000]!.c} {h[a - 0x6000]!.lo} {h[a - 0x6000]!.hi}"
    IO.FS.createDirAll "../private/iface"
    IO.FS.writeFile "../private/iface/gen.txt" ("\n".intercalate t.toList ++ "\n")
  return 0
