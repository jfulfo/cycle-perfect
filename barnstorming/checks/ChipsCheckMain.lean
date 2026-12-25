import Cart.Code.Machine
import Barn.Console
/-! Is the assumption `Chips` true of a console?  Here the picture chip is not told what to answer: `Barn/Console.lean` works it out from the
beam, the sprites and the playfield.  The program is run with those answers, and at every instruction the clauses of `Chips` and `Shows` are
evaluated as they stand in `Cart/Code/Base.lean`.  A single false case would mean that the theorems do not speak about that run.
With `full` the function `next` of the theorems is run next to it, fed with the same answers, and all registers and the RAM are compared
after every instruction.
Usage: `chipscheck ROM [old-][noisy-]full|clauses GAMES trace...` (only the inputs of the traces are used), `chipscheck ROM power SEED N PARTS`. -/
open Barn Barn.Code Mach Mos Atari

def toInput (n : Nat) : Input :=
  { up := n.testBit 0, down := n.testBit 1, button := n.testBit 4, leftA := n.testBit 5,
    rightA := n.testBit 6, reset := n.testBit 7, other := n.testBit 2 || n.testBit 3 }

/-- `Shows i K`, clause by clause. -/
def showsOk (i : Input) (K : Nat → Nat) : Bool :=
  K 256 / 16 % 2 == (!i.up).toNat && K 256 / 32 % 2 == (!i.down).toNat && (K 256 == 255) == (!i.up && !i.down && !i.other) &&
  K 257 % 2 == (!i.reset).toNat && K 257 / 2 % 2 == 1 && K 257 / 64 % 2 == i.leftA.toNat && K 257 / 128 % 2 == i.rightA.toNat &&
  K 258 / 128 % 2 == (!i.button).toNat && K 256 < 256 && K 257 < 256 && K 258 < 256

/-- What the chips read during this instruction (`m'` is the console after it).  For an address that it did not read
any value will do (`next` does not look at it): the one that `Chips` wants for the fire button, otherwise what a read in the third cycle (fourth for the RIOT) would give. -/
def ioOf (R : Rom) (K : Nat → Nat) (m m' : Con) : Io := fun a =>
  if m'.chipA = a then m'.chipV else if a = 12 then K 258 else if a < 256 then (m.tick.tick.rd R a).1 else (m.tick.tick.tick.rd R a).1

def ramOf (b : ByteArray) (i : Nat) : Nat := if h : i < b.size then b[i].toNat else 0
def stateOf (m : Con) : MS :=
  ⟨{ a := m.a, x := m.x, y := m.y, sp := m.s, pc := m.pc, c := m.fc, z := m.fz, i := m.fi, d := m.fd, v := m.fv, n := m.fn }, ramOf m.ram⟩

structure Tally where
  instrs : Nat := 0
  lanes : Nat := 0
  laneHits : Nat := 0
  builds : Nat := 0
  buildHits : Nat := 0
  high : Nat := 0       -- greatest height at a latch read, and reads above 125, where the tables say `false`
  above : Nat := 0
  mills : Nat := 0      -- contacts with a windmill
  seenLane : Array Bool := Array.replicate (3 * 128 * 256) false
  seenBuild : Array Bool := Array.replicate (2 * 128 * 256) false

/-- `Chips K s io`, clause by clause.  (`OLD` is the clause for the fire button as it was until this check found it false.) -/
def chipsOk (old : Bool) (K : Nat → Nat) (s : MS) (io : Io) : Bool :=
  (io 0x280 % 256 == K 256 && io 0x282 % 256 == K 257 && (if old then io 0x0C % 256 == K 258 else bit7 (io 0x0C % 256) == bit7 (K 258))) &&
  (s.cpu.pc != 0xF2F0 || bit7 (s.cpu.a ||| io 0x02 % 256) == gooseTouched s.ram s.cpu.x) &&
  (s.cpu.pc != 0xF485 || bit7 (s.cpu.a ||| io 0x02 % 256) == buildingTouched s.ram)

partial def toMark (R : Rom) (old full : Bool) (K : Nat → Nat) (m : Con) (t : Tally) : Except String (Con × Tally) :=
  let s := stateOf m
  let m := { m with chipA := 65536 }
  let m' := m.step R
  let io := ioOf R K m m'
  let latch := m.pc == 0xF2F0 || m.pc == 0xF485 || m'.chipA == 12
  if (latch || full) && !chipsOk old K s io then
    .error s!"CHIPS FALSE at pc {m.pc}: fire button register {io 12} for {K 258}, a {m.a} x {m.x} cxp0fb {io 2} y {s.ram 15} x0 {s.ram 0x68} xb {s.ram 0x5F} lanes {(List.range 3).map fun k => (s.ram (0x69 + k), s.ram (0x61 + k) % 16, s.ram (0x6E + k))} pa {s.ram 16} wa {s.ram 17} idx {s.ram 0x24} wide {s.ram 0x73}"
  else
    let same := !full || (match next rom io s with
      | none => false
      | some u => let v := stateOf m'
        u.cpu == v.cpu && (List.range 128).all fun i => u.ram i == v.ram i)
    if m'.jam then .error s!"not a 6502 instruction at {m.pc}"
    else if !same then .error s!"next AND CONSOLE DIFFER at pc {m.pc}"
    else
      let t := { t with instrs := t.instrs + 1 }
      let y := s.ram 15
      let t := if m.pc == 0xF2F0 || m.pc == 0xF485 then { t with high := max t.high y, above := t.above + (decide (125 < y)).toNat } else t
      let t := if m.pc == 0xF2F0 then
          let h := gooseTouched s.ram s.cpu.x
          let c := ((s.cpu.x - 1) * 128 + s.ram 15 % 128) * 256 + s.ram (0x68 + s.cpu.x)
          { t with lanes := t.lanes + 1, laneHits := t.laneHits + h.toNat, seenLane := t.seenLane.setIfInBounds c true }
        else if m.pc == 0xF485 then
          let h := buildingTouched s.ram
          let w := s.ram 0x73 != 0
          let c := (w.toNat * 128 + s.ram 15 % 128) * 256 + s.ram (if w then 0x5F else 0x68)
          { t with builds := t.builds + 1, buildHits := t.buildHits + h.toNat, mills := t.mills + (h && !w).toNat, seenBuild := t.seenBuild.setIfInBounds c true }
        else t
      if m'.pc == mark then .ok (m', t) else toMark R old full K m' t

/-- The first value that the fire button register gives in this frame. -/
partial def firstFire (R : Rom) (m : Con) : Nat :=
  let m' := ({ m with chipA := 65536 } : Con).step R
  if m'.chipA = 12 then m'.chipV else if m'.pc == mark || m'.jam then (if m.fire then 0 else 128) else firstFire R m'

def report (t : Tally) (frames games fins : Nat) : String :=
  s!"{games} games, {frames} frames, {t.instrs} instructions: every clause true. Goose latches read {t.lanes} ({t.laneHits} contacts, {t.seenLane.count true} different lane, height, x); building latches read {t.builds} ({t.buildHits} contacts, {t.mills} of them windmills, {t.seenBuild.count true} different kind, height, x); greatest height {t.high}, {t.above} latch reads above 125; {fins} finished"

def main (args : List String) : IO UInt32 := do
  match args with
  | [romf, "power", seed, n, mask] =>
    -- random contents of RAM, registers, timer and picture chip at power-on, then two frames and Reset, button
    let bytes ← IO.FS.readBinFile romf
    let R : Rom := fun a => (bytes.get! a).toNat
    let mut g := mkStdGen seed.toNat!
    let mut t : Tally := {}
    let mut frames := 0
    let mut badBoot := 0; let mut badLater := 0; let mut first := ""; let mut hist : Array Nat := Array.replicate 9 0
    let on := fun (k : Nat) => (mask.toNat!).testBit k
    for _ in [0:n.toNat!] do
      let mut l : Array Nat := #[]
      for _ in [0:170] do
        let (v, g') := randNat g 0 255; g := g'; l := l.push v
-- which parts are random (the beam only at the clocks where a processor cycle can begin: WSYNC never ends otherwise): 0 RAM, 1 processor, 2 timer, 3 beam, 4 latches, 5 playfield, 6 player 0, 7 player 1
      let part := fun (i : Nat) => if i < 128 then 0 else if i < 138 then 1 else if i < 141 then 2 else if i < 142 then 3 else if i < 144 then 4
        else if i < 147 then 5 else if i < 157 then 6 else 7
      let junk := l
      let q := fun (i : Nat) => if on (part i) then junk[i]! else 0
      let pl := fun (k : Nat) => ({ c := q k % 160, on := q (k+1) % 2 == 1, sc := q (k+2) % 8, grp := q (k+3), nusiz := q (k+4), hm := q (k+5) / 16 * 16, ref := q (k+6) % 2 == 1, moving := q (k+7) % 2 == 1 } : Player)
      let m : Con := { ram := ⟨(Array.range 128).map fun i => (q i).toUInt8⟩, pc := R 0xFFC + 256 * R 0xFFD, a := q 128, x := q 129, y := q 130, s := q 131, fc := q 132 % 2 == 1, fz := q 133 % 2 == 1, fi := q 134 % 2 == 1, fd := q 135 % 2 == 1, fv := q 136 % 2 == 1, fn := q 137 % 2 == 1, timer := q 138, interval := 1024, sub := q 139 * 4, expired := q 140 % 2 == 1, hctr := q 141 % 76 * 3, cxpf := q 142 % 2 == 1, cxpp := q 143 % 2 == 1, loose := q 143 * 1000 + 1, ctrlpf := q 144, pf := q 145 * 256 + q 146, p0 := pl 147, p1 := pl 157 }
      let mut c := m
      let mut k := 0
      for i in [({} : Input), {}, { reset := true }, { button := true }, { button := true, up := true }, { button := true, up := true }, { button := true }, { up := true }] do
        c := c.keys i
        let sticks := c.swcha; let sw := c.swchb; let fire := if c.fire then 0 else 128
        let K : Nat → Nat := fun n => if n = 256 then sticks else if n = 257 then sw else fire
        if !showsOk i K then IO.println "SHOWS FALSE"; return 1
        match toMark R false true K c t with
        | .error e =>
          hist := hist.modify k (· + 1)
          if k = 0 then badBoot := badBoot + 1 else badLater := badLater + 1
          if first == "" then first := s!"frame {k}: {e}"
          if k > 0 then break
          c := c.toSync R 200000
        | .ok (c', t') => c := c'; t := t'; frames := frames + 1
        k := k + 1
    IO.println s!"parts {mask}, {n} random power-on states: Chips false in the boot picture of {badBoot}, in a later frame of {badLater} {hist}. {first}"
    IO.println s!"the other frames: {report t frames n.toNat! 0}"
    return 0
  | romf :: mode :: games :: traces =>
    let bytes ← IO.FS.readBinFile romf
    let R : Rom := fun a => (bytes.get! a).toNat
    let full := mode.endsWith "full"
    let old := mode.startsWith "old-"
    let noise := if (mode.splitOn "noisy-").length > 1 then 77777 else 0
    for p in traces do
      let mut t : Tally := {}
      let h ← IO.FS.Handle.mk p .read
      let mut m : Con := { ram := ⟨Array.replicate 128 0⟩ }
      let mut r := powerOn
      let mut frames := 0; let mut n := 0; let mut gs := 0; let mut fins := 0
      repeat
        let line ← h.getLine
        if line.isEmpty then break
        let c := ((line.takeWhile (· != ' ')).trimAscii.toString).toNat!
        if c == 9999 then
          if gs == games.toNat! then break
          gs := gs + 1; n := 0; r := powerOn
          match toMark R false full (fun k => if k = 256 then 255 else if k = 257 then 63 else 128)
              { ram := ⟨Array.replicate 128 (gs * 37 % 256).toUInt8⟩, pc := R 0xFFC + 256 * R 0xFFD, loose := if noise = 0 then 0 else noise + 2 * gs } t with
          | .error e => IO.println s!"{p}: boot of game {gs}: {e}"; return 1
          | .ok (m', t') => m := m'; t := t'
        else
          let i := toInput c
          m := m.keys i
          let sticks := m.swcha; let sw := m.swchb; let fire := if m.fire then 0 else 128
          let K : Nat → Nat := fun n => if n = 256 then sticks else if n = 257 then sw else fire
          if !showsOk i K then IO.println s!"{p}: SHOWS FALSE for {c}"; return 1
          -- the old clause asks for one byte per frame, whichever: take the first one that is read in the frame
          let K : Nat → Nat := if old then (let v := firstFire R m; fun n => if n = 258 then v else K n) else K
          let res := toMark R old full K m t
          match res with
          | .error e => IO.println s!"{p}: game {gs} frame {n}: {e}"; return 1
          | .ok (m', t') =>
            m := m'; t := t'
            r := Barn.frame cart r i
            if m.view != r.view then IO.println s!"{p}: game {gs} frame {n}: RAM AND RULES DIFFER"; return 1
            if r.fin then fins := fins + 1; IO.println s!"{p}: finished in frame {n}"
          n := n + 1; frames := frames + 1
      IO.println s!"{p}: {report t frames gs fins}"
    return 0
  | _ => IO.println "usage"; return 2
