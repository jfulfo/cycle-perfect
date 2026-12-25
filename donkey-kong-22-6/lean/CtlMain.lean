import DK.TabRead
import DK.Top.Good
import DK.Seg.MA
import DK.Seg.Xc
import DK.Seg.MB
import DK.Seg.MC
/-!
Controls for DK/Tables.lean (not part of the proof): the checks run natively, first as they are, then on versions that must be refused.
usage: ctl [full]
-/
open DK DK.Row DK.Ex
def Tab.list : Tab → List (Nat × Nat) → List (Nat × Nat) | .nil, r => r | .node l c w t, r => Tab.list l ((c, w) :: Tab.list t r)
instance : Inhabited Tab := ⟨.nil⟩
partial def mk (a : Array (Nat × Nat)) (lo hi : Nat) : Tab := if lo ≥ hi then .nil else let m := (lo + hi) / 2; let p := a[m]!; .node (mk a lo m) p.1 p.2 (mk a (m + 1) hi)
def ofA (a : Array (Nat × Nat)) : Tab := mk a 0 a.size
def allG (d : Nat) (g l f : Tab) : Bool := g.all (rowG d g l f groundL) && (l.all (rowG d g l f ladderL) && f.all (rowF d g l f))
def stepOk (dd hh : Nat) : Bool := allT (fun S => (List.range 8).all fun e => !Nat.beq (S / 2 ^ e % 2) 1 || (List.range 9).all fun j =>
    Nat.ble (fld hh (9 * (S - 2 ^ e) + e)) (fld hh (9 * S + j) + fld dd (9 * e + j))) 8 0
def boundOk (n : Nat) : Bool := (List.range 9).all fun j => Nat.ble n (fld dataH j)
def say (s : String) (b want : Bool) : IO Nat := do
  IO.println s!"{if b == want then "ok   " else "WRONG"} {s}: {if b then "accepted" else "refused"}"; (← IO.getStdout).flush; return if b == want then 0 else 1
def eqV (v w : V) : Bool := v.lo == w.lo && v.hi == w.hi && v.z == w.z && decide (v.e = w.e)
def eqA (a b : AS) : Bool := toString (repr a) == toString (repr b)
partial def eqT : Tr → Tr → Bool
  | .leaf a, .leaf b => eqA a b
  | .br l, .br m => l.length == m.length && (l.zip m).all fun p => p.1.1.length == p.2.1.length && (p.1.1.zip p.2.1).all (fun q => decide (q.1.e = q.2.e) && q.1.lo == q.2.lo && q.1.hi == q.2.hi) && eqT p.1.2 p.2.2
  | _, _ => false
def treesOk (R : Nat) : Bool := (LJ.all fun p => match go R TJ p.d p.k p.A.tag with | some t => eqT t p.t | none => false) &&
  LR.all fun p => match go R TR p.d p.k p.A.tag with | some t => eqT t p.t | none => false
unsafe def outs (N w k : Nat) : IO (Bool × Array (Nat × Nat × Nat)) := do
  let r ← IO.mkRef (#[] : Array (Nat × Nat × Nat))
  let ok := frame dataD (fun N' w' k' => match unsafeIO (r.modify fun a => a.push (N', w', k')) with | .ok _ => true | .error _ => false) N w k
  if ok then return (true, ← r.get) else return (false, ← r.get)
/-- frames that `fly` runs for a row, without running them: equal cases are merged, but counted -/
unsafe def cost (N0 w0 : Nat) : IO (Nat × Nat × Nat × Bool) := do
  let mut cur : Array ((Nat × Nat × Nat) × Nat) := #[((N0, w0, 0), 1)]
  let mut tot := 0; let mut dist := 0; let mut len := 0; let mut good := true
  while cur.size > 0 && len < 121 do
    len := len + 1
    let mut nx : Array ((Nat × Nat × Nat) × Nat) := #[]
    for ((N, w, k), m) in cur do
      tot := tot + m; dist := dist + 1
      let (ok, os) ← outs N w k
      if !ok then good := false
      for (N', w', k') in os do if is N' 0x6216 1 then
        let c := (N' &&& airM, w', k')
        match nx.findIdx? fun e => e.1 == c with
        | some i => nx := nx.modify i fun e => (e.1, e.2 + m)
        | none => nx := nx.push (c, m)
    cur := nx
  return (tot, dist, len, good)
/-- the certificates that the theorem uses, apart from J, R (32 exact pieces) and X (timer) -/
def certs : List (String × Cert) := [("D0", Seg.D0), ("D1", Seg.D1), ("D2", Seg.D2), ("D3", Seg.D3), ("D4", Seg.D4), ("D5", Seg.D5), ("D6", Seg.D6), ("D7", Seg.D7), ("E1", Seg.E1), ("E2", Seg.E2), ("F", Seg.F), ("G0", Seg.G0), ("G1", Seg.G1), ("G2", Seg.G2), ("G3", Seg.G3), ("G4", Seg.G4), ("G5", Seg.G5), ("G6", Seg.G6), ("G7", Seg.G7), ("G8", Seg.G8), ("H", Seg.H), ("K1", Seg.K1), ("K3", Seg.K3), ("MA", Seg.MA), ("MB", Seg.MB), ("MC", Seg.MC), ("P", Seg.P), ("S", Seg.S)]
/-- every part of the proof that looks at the ROM, on another ROM; answer: the parts that refuse it -/
def refusedBy (R : Nat) : List String :=
  (certs.filter fun p => !p.2.part R 3000 0 p.2.ns.flat.length).map (·.1) ++
  (if xRun R Seg.X.T 300 lastFrame 0 (clock 0)
     && (match go R Seg.X.T (dX 0) 300 (midA ((0x6200, .k 0) :: mask0)) with | some t => Tr.all (fun _ => false) 300 t | none => false)
     && (match go R Seg.X.T (dX (1 <<< 0xD2)) 300 (midA ((0x6200, lifeV) :: mask0)) with
         | some t => Tr.all (fun W => W.sub Seg.X.T (leaveA ((0x6200, lifeV) :: mask0))) 300 t | none => false)
   then [] else ["X (timer, death, rivet count)"]) ++
  (if treesOk R then [] else ["J/R (movement, hammer, rivets)"])
unsafe def main (args : List String) : IO UInt32 := do
  if args.head? == some "cells" then for p in startCells do IO.println s!"{p.1} {p.2}"
  if args.head? == some "cells" then return 0
  let n (i : Nat) : Nat := ((args[i]?).bind String.toNat?).getD 0
  if args.head? == some "sweep" then  -- sweep FROM TO: is the byte noticed by the 32 trees, with the lowest bit / all bits changed?
    for a in [n 1 : n 2 + 1] do
      let f (x : Nat) : String := if treesOk (rom ^^^ (x <<< (8 * a))) then "accepted" else "refused"
      IO.println s!"{String.ofList (Nat.toDigits 16 a)} {f 1} {f 255}"; (← IO.getStdout).flush
    return 0
  if args.head? == some "byte" then  -- byte ADDR VALUE [ADDR VALUE ...] (decimal, or hexadecimal as 0x1E80): all parts that look at the ROM, one changed byte at a time
    let num (t : String) : Nat := if t.startsWith "0x" then t.toList.drop 2 |>.foldl (fun n c => 16 * n + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)) 0 else t.toNat?.getD 0
    let v := (args.drop 1).map num
    for i in [0 : v.length / 2] do
      let a := v[2 * i]!; let x := v[2 * i + 1]! % 256; let h (n : Nat) := String.ofList (Nat.toDigits 16 n)
      let old := rom >>> (8 * a) % 256
      let r := if a < 16384 then refusedBy (rom ^^^ ((old ^^^ x) <<< (8 * a))) else ["no such address"]
      IO.println s!"byte {h a} set to {h x}{if old == x then " (unchanged)" else ""}: {if r.isEmpty then "accepted by every part" else "refused by " ++ ", ".intercalate r}"; (← IO.getStdout).flush
    return 0
  if args.head? == some "cost" then  -- cost FROM TO STEP: flights
    let F := (Tab.list tabFlight []).toArray
    let mut i := n 1; let mut t := 0; let mut d := 0
    while i < min F.size (n 2) do
      let (a, b, l, ok) ← cost (dec firstL.reverse F[i]!.1 0) F[i]!.2
      t := t + a; d := d + b
      IO.println s!"flight {i}: fly runs {a} frames, {b} different, length {l}, {ok}"; (← IO.getStdout).flush
      i := i + max 1 (n 3)
    IO.println s!"sum {t}, different {d}"
    return 0
  if args.head? == some "dup" then  -- dup FLIGHT: where equal cases come from
    let F := (Tab.list tabFlight []).toArray
    let hx (n : Nat) : String := String.ofList (Nat.toDigits 16 n)
    let mut cur : Array (Nat × Nat × Nat) := #[(dec firstL.reverse F[n 1]!.1 0, F[n 1]!.2, 0)]
    let mut fr := 0
    while cur.size > 0 && fr < 121 do
      fr := fr + 1
      let mut nx : Array (Nat × Nat × Nat) := #[]
      for (N, w, k) in cur do
        let (_, os) ← outs N w k
        let air := os.filter fun o => is o.1 0x6216 1
        let ds := air.foldl (fun (r : Array (Nat × Nat × Nat)) o => let c := (o.1 &&& airM, o.2); if r.contains c then r else r.push c) #[]
        let raw := air.foldl (fun (r : Array (Nat × Nat × Nat)) o => if r.contains o then r else r.push o) #[]
        let diff := cellL.filter fun a => raw.any fun o => val o.1 a != val raw[0]!.1 a
        IO.println s!"frame {fr}: x {val N 0x6203 - 256} y {val N 0x6205 - 256} 6214 {val N 0x6214 - 256} 6291 {val N 0x6291 - 256} crossing {crossing N}: cases J {(splitAll [splitW, splitJ] N).length}, outcomes {air.size}, unmasked {raw.size}, different {ds.size}; differ in {diff.map hx}"
        for c in ds do if !nx.contains c then nx := nx.push c
      cur := nx
    return 0
  if args.head? == some "mut" then  -- mut K: the whole check (all rows) on changed tables
    let G := (Tab.list tabGround []).toArray; let L := (Tab.list tabLadder []).toArray; let F := (Tab.list tabFlight []).toArray
    let k := n 1
    let larger (j : Nat) : Array (Nat × Nat) × String :=
      let (c, w) := G[j]!
      let i := ((List.range 9).find? fun i => fld w i < 19999 && fld w i > 0).getD 8
      (G.set! j (c, setF w i (fld w i + 1)), s!"ground row {j}: distance {i} ({fld w i}) one larger")
    let t (j : Nat) (nm : String) (a : Array (Nat × Nat)) : String := s!"{nm} row {j} of {a.size} taken out"
    let r ← match k with
      | 0 => say "ALL ROWS as they are" (allG dataD tabGround tabLadder tabFlight) true
      | 1 => say (t 100 "ground" G) (allG dataD (ofA (G.eraseIdxIfInBounds 100)) tabLadder tabFlight) false
      | 2 => say (t 20000 "ground" G) (allG dataD (ofA (G.eraseIdxIfInBounds 20000)) tabLadder tabFlight) false
      | 3 => say (t 700 "ladder" L) (allG dataD tabGround (ofA (L.eraseIdxIfInBounds 700)) tabFlight) false
      | 4 => say (larger 3000).2 (allG dataD (ofA (larger 3000).1) tabLadder tabFlight) false
      | 5 => say (larger 15000).2 (allG dataD (ofA (larger 15000).1) tabLadder tabFlight) false
      | 6 => say "distance start -> rivet 6 (217) claimed as 218" (allG (setF dataD (9 * 6 + 8) 218) tabGround tabLadder tabFlight) false
      | 7 => do
        let j := (F.findIdx? fun r => is (dec firstL.reverse r.1 0) 0x6214 0).getD 0
        say (t j "take-off: flight" F) (allG dataD tabGround tabLadder (ofA (F.eraseIdxIfInBounds j))) false
      | _ => do
        -- a flight needs one frame more than its row says
        let j := (F.findIdx? fun r => fld r.2 9 == 115).getD 0
        let (c, w) := F[j]!
        say s!"flight row {j}: 115 frames claimed as 114" (allG dataD tabGround tabLadder (ofA (F.set! j (c, setF w 9 114)))) false
    return if r == 0 then 0 else 1
  if args.head? == some "time" then  -- time FROM TO: ground rows
    let G := (Tab.list tabGround []).toArray
    let t0 ← IO.monoMsNow
    let mut c := 0
    for i in [n 1 : min G.size (n 2)] do if rowG dataD tabGround tabLadder tabFlight groundL G[i]!.1 G[i]!.2 then c := c + 1
    IO.println s!"{c} rows of the ground good in {(← IO.monoMsNow) - t0} ms"
    return 0
  let G := (Tab.list tabGround []).toArray; let L := (Tab.list tabLadder []).toArray; let F := (Tab.list tabFlight []).toArray
  IO.println s!"rows: ground {G.size}, ladder {L.size}, flights {F.size}"
  let mut bad := 0
  bad := bad + (← say "distances and least times fit together" (stepOk dataD dataH) true)
  bad := bad + (← say "least time for all eight rivets is at least 1231 (what the proof needs)" (boundOk 1231) true)
  bad := bad + (← say "... 1289" (boundOk 1289) true)
  bad := bad + (← say "... 1290" (boundOk 1290) true)
  bad := bad + (← say "... 1291" (boundOk 1291) false)
  let mut up := dataH
  for j in [0:9] do if fld up j == 1290 then up := setF up j 1291
  bad := bad + (← say "the entry 1290 raised to 1291" (stepOk dataD up) false)
  let mut n := 0
  for e in [0:8] do for j in [0:9] do if e != j && stepOk (setF dataD (9 * e + j) (fld dataD (9 * e + j) - 1)) dataH then n := n + 1
  IO.println s!"distance entries that may be one smaller without a change of the least times: {n} of 64 (the rows below still refuse larger ones)"
  bad := bad + (← say "the start of the screen" (checkStart ()) true)
  bad := bad + (← say "the trees of the 32 pieces, from the ROM" (treesOk rom) true)
  for a in [0x1AD5, 0x1B92, 0x1C5A, 0x1C64, 0x1CCB, 0x1CEE, 0x1D0B, 0x2985, 0x1A37, 0x1A60, 0x2AAF, 0x2ACE, 0x1F4C, 0x1998 + 1] do
    bad := bad + (← say s!"the trees, ROM byte {Nat.toDigits 16 a |> String.ofList} changed" (treesOk (rom ^^^ (1 <<< (8 * a)))) false)
  -- what the claim says about the mode of the game (600A)
  let withMode (v : V) : Bool := LR.all fun p => (go rom TR p.d p.k { p.A.tag with sto := (0x600A, v) :: p.A.sto }).isSome
  bad := bad + (← say "mode 0C (play)" (withMode (.k 0x0C)) true)
  bad := bad + (← say "mode 0D (he has died: over)" (withMode (.k 0x0D)) true)
  bad := bad + (← say "mode 16 (level completed)" (withMode (.k 0x16)) false)
  bad := bad + (← say "mode 0C or 0D, not known which" (withMode ⟨0x0C, 0x0D, 0, none⟩) false)
  -- two bytes that the code does run but whose exact value the claim does not use: the tune number written to 6089 (the tables claim 0..11 only),
  -- and the address 6227 in a test for "is it 1" (6226 is 0, 6227 is 4: same way; 6200 may be 1: other way)
  bad := bad + (← say "2F04 = 5, still a tune number in 0..11" (treesOk (rom ^^^ (1 <<< (8 * 0x2F04)))) true)
  bad := bad + (← say "2F04 = 44, outside 0..11" (treesOk (rom ^^^ (0x40 <<< (8 * 0x2F04)))) false)
  bad := bad + (← say "2B2A = 26, reads 6226" (treesOk (rom ^^^ (1 <<< (8 * 0x2B2A)))) true)
  bad := bad + (← say "2B2A = 0, reads 6200" (treesOk (rom ^^^ (0x27 <<< (8 * 0x2B2A)))) false)
  IO.println s!"{bad} wrong answers"
  return if bad == 0 then 0 else 1
