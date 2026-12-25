/-!
# The main board of Donkey Kong as a machine in Lean, with clock cycles

Z80 (the instructions this program uses; any other instruction, and any access outside the memory map, sets `bad`), 6000-6BFF work RAM, 7000-73FF sprite RAM,
7400-77FF video RAM, the DMA chip's registers, the interrupt switch and the interrupt at the end of every frame of 50,688 cycles.
`w` is the assumption about the DMA: copying `n` bytes holds the CPU for `8 n + w` cycles, always.
Not in the model: the sound board (the program reads nothing from it), wait states at the video RAM, the refresh register and the two hidden registers of the Z80.
-/
namespace DKL

structure M where
  mem : ByteArray
  a : UInt8 := 0xFF
  f : UInt8 := 0xFF
  b : UInt8 := 0
  c : UInt8 := 0
  d : UInt8 := 0
  e : UInt8 := 0
  h : UInt8 := 0
  l : UInt8 := 0
  a2 : UInt8 := 0
  f2 : UInt8 := 0
  b2 : UInt8 := 0
  c2 : UInt8 := 0
  d2 : UInt8 := 0
  e2 : UInt8 := 0
  h2 : UInt8 := 0
  l2 : UInt8 := 0
  ix : UInt16 := 0xFFFF
  iy : UInt16 := 0xFFFF
  sp : UInt16 := 0xFFFF
  pc : UInt16 := 0
  /-- cycles since the start of the frame, plus 1 (an instruction may end in the last cycle of a frame, so that the next frame begins one cycle early) -/
  t : UInt32 := 1
  halted : Bool := false
  iff : Bool := false
  nmiOn : Bool := false
  nmiWait : Bool := false
  /-- DMA chip: next byte is the high one; request line; addresses and counts of the two channels used, and of the other two -/
  half : Bool := false
  drq : Bool := false
  da0 : UInt16 := 0
  da1 : UInt16 := 0
  da2 : UInt16 := 0
  da3 : UInt16 := 0
  dc0 : UInt16 := 0
  dc1 : UInt16 := 0
  dc2 : UInt16 := 0
  dc3 : UInt16 := 0
  stick : UInt8 := 0
  coin : UInt8 := 0
  /-- something happened that the model does not cover -/
  bad : Bool := false
deriving DecidableEq

@[inline] def u16 (h l : UInt8) : UInt16 := h.toUInt16 <<< 8 ||| l.toUInt16
@[inline] def hi (v : UInt16) : UInt8 := (v >>> 8).toUInt8
@[inline] def lo (v : UInt16) : UInt8 := v.toUInt8
@[inline] def M.bc (s : M) := u16 s.b s.c
@[inline] def M.de (s : M) := u16 s.d s.e
@[inline] def M.hl (s : M) := u16 s.h s.l
@[inline] def M.sbc (s : M) (v : UInt16) : M := { s with b := hi v, c := lo v }
@[inline] def M.sde (s : M) (v : UInt16) : M := { s with d := hi v, e := lo v }
@[inline] def M.shl (s : M) (v : UInt16) : M := { s with h := hi v, l := lo v }

/-! ### Memory -/
/-- addresses that can be read -/
@[inline] def rdOk (a : UInt16) : Bool :=
  a < 0x4000 || (0x6000 ≤ a && a < 0x6C00) || (0x7000 ≤ a && a < 0x7800) || a == 0x7C00 || a == 0x7C80 || a == 0x7D00 || a == 0x7D80
@[inline] def rd (s : M) (a : UInt16) : UInt8 :=
  if a < 0x7800 then s.mem.get! a.toNat
  else if a == 0x7C00 then s.stick else if a == 0x7D00 then s.coin else if a == 0x7D80 then 0x80 else 0
/-- after a read at `a` -/
@[inline] def M.seen (s : M) (a : UInt16) : M := if rdOk a then s else { s with bad := true }

@[inline] def M.poke (s : M) (a : UInt16) (v : UInt8) : M :=
  let m := s.mem
  let s := { s with mem := ByteArray.empty }
  { s with mem := m.set! a.toNat v }

def copy : Nat → ByteArray → UInt16 → UInt16 → ByteArray
  | 0, m, _, _ => m
  | n + 1, m, x, y => copy n (m.set! y.toNat (m.get! x.toNat)) (x + 1) (y + 1)

def setHalf (half : Bool) (r : UInt16) (v : UInt8) : UInt16 :=
  if half then (r &&& (0x00FF : UInt16)) ||| (v.toUInt16 <<< (8 : UInt16)) else (r &&& (0xFF00 : UInt16)) ||| v.toUInt16

def wrIO (w : UInt32) (s : M) (a : UInt16) (v : UInt8) : M :=
  if 0x7800 ≤ a && a ≤ 0x7807 then
    let g (r : UInt16) := setHalf s.half r v
    let s := if a == 0x7800 then { s with da0 := g s.da0 } else if a == 0x7801 then { s with dc0 := g s.dc0 }
      else if a == 0x7802 then { s with da1 := g s.da1 } else if a == 0x7803 then { s with dc1 := g s.dc1 }
      else if a == 0x7804 then { s with da2 := g s.da2 } else if a == 0x7805 then { s with dc2 := g s.dc2 }
      else if a == 0x7806 then { s with da3 := g s.da3 } else { s with dc3 := g s.dc3 }
    { s with half := !s.half }
  else if a == 0x7808 then { s with half := false }
  else if a == 0x7D84 then
    if v &&& 1 == 1 then { s with nmiOn := true } else { s with nmiOn := false, nmiWait := false }
  else if a == 0x7D85 then
    let s := if v &&& 1 == 1 && !s.drq then
        let n := (s.dc0 &&& 0x3FFF).toUInt32 + 1
        -- the copy must go from work RAM to sprite RAM
        if 0x6000 ≤ s.da0 && s.da0.toUInt32 + n ≤ 0x6C00 && 0x7000 ≤ s.da1 && s.da1.toUInt32 + n ≤ 0x7400 then
          let x := s.da0; let y := s.da1; let m := s.mem
          let s := { s with mem := ByteArray.empty, t := s.t + 8 * n + w }
          { s with mem := copy n.toNat m x y }
        else { s with bad := true }
      else s
    { s with drq := v &&& 1 == 1 }
  else if a &&& 0xFF00 == 0x7C00 || a &&& 0xFF00 == 0x7D00 then s -- sound, colours, flip: nothing the program can read
  else if 0x6C00 ≤ a && a < 0x7000 then s -- no chip there; the program clears 6000-6FFF once at power-on
  else { s with bad := true }

@[inline] def wr (w : UInt32) (s : M) (a : UInt16) (v : UInt8) : M :=
  if (0x6000 ≤ a && a < 0x6C00) || (0x7000 ≤ a && a < 0x7800) then s.poke a v else wrIO w s a v

/-! ### Flags -/
@[inline] def fl (p : Bool) (v : UInt8) : UInt8 := if p then v else 0
@[inline] def par (v : UInt8) : Bool :=
  let x := v ^^^ (v >>> 4); let x := x ^^^ (x >>> 2); let x := x ^^^ (x >>> 1); x &&& 1 == 0
@[inline] def sz (v : UInt8) : UInt8 := (v &&& 0xA8) ||| fl (v == 0) 0x40

@[inline] def M.add (s : M) (v c : UInt8) : M :=
  let r : UInt16 := s.a.toUInt16 + v.toUInt16 + c.toUInt16
  let q := lo r
  { s with a := q, f := sz q ||| ((s.a ^^^ v ^^^ q) &&& 0x10) ||| fl ((~~~(s.a ^^^ v) &&& (s.a ^^^ q)) &&& 0x80 != 0) 4 ||| fl (r > 255) 1 }
/-- difference and flags -/
@[inline] def subF (a v c : UInt8) : UInt8 × UInt8 :=
  let q := a - v - c
  (q, sz q ||| ((a ^^^ v ^^^ q) &&& 0x10) ||| fl (((a ^^^ v) &&& (a ^^^ q)) &&& 0x80 != 0) 4 ||| 2 ||| fl (a.toUInt16 < v.toUInt16 + c.toUInt16) 1)
@[inline] def M.log (s : M) (q h : UInt8) : M := { s with a := q, f := sz q ||| h ||| fl (par q) 4 }
@[inline] def M.alu (s : M) (k v : UInt8) : M :=
  if k == 0 then s.add v 0 else if k == 1 then s.add v (s.f &&& 1)
  else if k == 2 then let r := subF s.a v 0; { s with a := r.1, f := r.2 }
  else if k == 3 then let r := subF s.a v (s.f &&& 1); { s with a := r.1, f := r.2 }
  else if k == 4 then s.log (s.a &&& v) 0x10 else if k == 5 then s.log (s.a ^^^ v) 0 else if k == 6 then s.log (s.a ||| v) 0
  else { s with f := ((subF s.a v 0).2 &&& 0xD7) ||| (v &&& 0x28) }
@[inline] def incF (f v : UInt8) : UInt8 := let r := v + 1; (f &&& 1) ||| sz r ||| fl (r &&& 15 == 0) 0x10 ||| fl (r == 0x80) 4
@[inline] def decF (f v : UInt8) : UInt8 := let r := v - 1; (f &&& 1) ||| sz r ||| fl (v &&& 15 == 0) 0x10 ||| fl (v == 0x80) 4 ||| 2
@[inline] def cond (f k : UInt8) : Bool :=
  let m : UInt8 := if k < 2 then 0x40 else if k < 4 then 1 else if k < 6 then 4 else 0x80
  (f &&& m != 0) == (k &&& 1 == 1)
@[inline] def M.reg (s : M) (k : UInt8) : UInt8 :=
  if k == 0 then s.b else if k == 1 then s.c else if k == 2 then s.d else if k == 3 then s.e else if k == 4 then s.h else if k == 5 then s.l else s.a
@[inline] def M.setReg (s : M) (k v : UInt8) : M :=
  if k == 0 then { s with b := v } else if k == 1 then { s with c := v } else if k == 2 then { s with d := v } else if k == 3 then { s with e := v }
  else if k == 4 then { s with h := v } else if k == 5 then { s with l := v } else { s with a := v }
/-- rotations and shifts: result and carry -/
def shift (k v f : UInt8) : UInt8 × UInt8 :=
  if k == 0 then (v <<< 1 ||| v >>> 7, v >>> 7) else if k == 1 then (v >>> 1 ||| v <<< 7, v &&& 1)
  else if k == 2 then (v <<< 1 ||| (f &&& 1), v >>> 7) else if k == 3 then (v >>> 1 ||| f <<< 7, v &&& 1)
  else if k == 4 then (v <<< 1, v >>> 7) else if k == 5 then (v >>> 1 ||| (v &&& 0x80), v &&& 1)
  else if k == 6 then (v <<< 1 ||| 1, v >>> 7) else (v >>> 1, v &&& 1)
/-- the CB instructions on a value: result and flags -/
def cb (op v f : UInt8) : UInt8 × UInt8 :=
  let n := op >>> 3 &&& 7
  if op < 0x40 then let r := shift n v f; (r.1, sz r.1 ||| fl (par r.1) 4 ||| r.2)
  else if op < 0x80 then
    let z := v >>> n &&& 1 == 0
    (v, (f &&& 1) ||| 0x10 ||| fl z 0x44 ||| fl (n == 7 && !z) 0x80 ||| (v &&& 0x28))
  else if op < 0xC0 then (v &&& ~~~(1 <<< n), f) else (v ||| 1 <<< n, f)
@[inline] def addwF (f : UInt8) (x y : UInt16) : UInt8 :=
  let r := x.toUInt32 + y.toUInt32
  (f &&& (0xC4 : UInt8)) ||| ((r >>> (8 : UInt32)).toUInt8 &&& (0x28 : UInt8)) ||| (((x.toUInt32 ^^^ y.toUInt32 ^^^ r) >>> (8 : UInt32)).toUInt8 &&& (0x10 : UInt8)) ||| fl (r > 65535) 1

/-! ### One instruction -/
@[inline] def M.tick (s : M) (n : UInt32) : M := { s with t := s.t + n }
@[inline] def M.skip (s : M) (n : UInt16) : M := { s with pc := s.pc + n }
@[inline] def rd16 (s : M) (a : UInt16) : UInt16 := u16 (rd s (a + 1)) (rd s a)
@[inline] def wr16 (w : UInt32) (s : M) (a v : UInt16) : M := wr w (wr w s a (lo v)) (a + 1) (hi v)
@[inline] def M.push (w : UInt32) (s : M) (v : UInt16) : M :=
  let p := s.sp
  let s := wr w s (p - 1) (hi v)
  let s := wr w s (p - 2) (lo v)
  { s with sp := p - 2 }
/-- signed displacement -/
@[inline] def sx (d : UInt8) : UInt16 := if d < 0x80 then d.toUInt16 else d.toUInt16 ||| 0xFF00

def stepED (w : UInt32) (s : M) : M :=
  let o := rd s s.pc
  let s := s.skip 1
  let rp : UInt16 := let k := o &&& 0x30; if k == 0 then s.bc else if k == 0x10 then s.de else if k == 0x20 then s.hl else s.sp
  let nn := rd16 s s.pc
  if o == 0xB0 || o == 0xA0 then
    let hl := s.hl; let de := s.de; let v := rd s hl; let n := v + s.a
    let bc := s.bc - 1
    let s := wr w (s.seen hl) de v
    let s := ((s.shl (hl + 1)).sde (de + 1)).sbc bc
    let f := (s.f &&& 0xC1) ||| fl (bc != 0) 4 ||| (n &&& 8) ||| fl (n &&& 2 != 0) 0x20
    if o == 0xB0 && bc != 0 then
      let pc := s.pc - 2
      { s with pc := pc, f := (f &&& 0xD7) ||| (hi pc &&& 0x28), t := s.t + 21 }
    else { s with f := f, t := s.t + 16 }
  else if o == 0xB1 || o == 0xA1 then
    let hl := s.hl; let v := rd s hl; let r := s.a - v; let h := (s.a ^^^ v ^^^ r) &&& 0x10 != 0
    let n := if h then r - 1 else r
    let bc := s.bc - 1
    let s := ((s.seen hl).shl (hl + 1)).sbc bc
    let f := (s.f &&& 1) ||| 2 ||| (r &&& 0x80) ||| fl (r == 0) 0x40 ||| fl h 0x10 ||| fl (bc != 0) 4 ||| (n &&& 8) ||| fl (n &&& 2 != 0) 0x20
    if o == 0xB1 && bc != 0 && r != 0 then
      let pc := s.pc - 2
      { s with pc := pc, f := (f &&& 0xD7) ||| (hi pc &&& 0x28), t := s.t + 21 }
    else { s with f := f, t := s.t + 16 }
  else if o &&& 0xC7 == 0x42 then
    let h := s.hl; let v := rp; let c := (s.f &&& 1).toUInt32
    let sb := o &&& 8 == 0
    let r : UInt32 := if sb then h.toUInt32 - v.toUInt32 - c else h.toUInt32 + v.toUInt32 + c
    let q := r.toUInt16
    let ov := if sb then ((h ^^^ v) &&& (h ^^^ q)) &&& 0x8000 != 0 else (~~~(h ^^^ v) &&& (h ^^^ q)) &&& 0x8000 != 0
    let f := (hi q &&& 0xA8) ||| fl (q == 0) 0x40 ||| (hi (h ^^^ v ^^^ q) &&& 0x10) ||| fl ov 4 ||| fl sb 2 ||| fl (r > 65535) 1
    ({ s with f := f, t := s.t + 15 }).shl q
  else if o == 0x43 || o == 0x53 || o == 0x73 then ((wr16 w s nn rp).skip 2).tick 20
  else if o == 0x4B || o == 0x5B || o == 0x7B then
    let v := rd16 s nn
    let s := (((s.seen nn).seen (nn + 1)).skip 2).tick 20
    if o == 0x4B then s.sbc v else if o == 0x5B then s.sde v else { s with sp := v }
  else if o == 0x44 then let r := subF 0 s.a 0; { s with a := r.1, f := r.2, t := s.t + 8 }
  else if o == 0x46 || o == 0x56 || o == 0x5E then s.tick 8
  else if o == 0x45 then
    let p := s.sp
    { (s.seen p).seen (p + 1) with pc := rd16 s p, sp := p + 2, t := s.t + 14 }
  else { s with bad := true }

/-- after the prefix DD (`y = false`) or FD -/
def stepXY (w : UInt32) (iy : Bool) (s : M) : M :=
  let i := if iy then s.iy else s.ix
  let set (s : M) (v : UInt16) : M := if iy then { s with iy := v } else { s with ix := v }
  let o := rd s s.pc
  let s := s.skip 1
  let d := rd s s.pc
  let a := i + sx d
  let nn := rd16 s s.pc
  let y := o >>> 3 &&& 7
  let z := o &&& 7
  if o == 0xCB then
    let q := rd s (s.pc + 1)
    let s := (s.skip 2).seen a
    if z == 3 && q &&& 7 == 6 then
      let r := cb q (rd s a) s.f
      if q &&& 0xC0 == 0x40 then { s with f := (r.2 &&& 0xD7) ||| (hi a &&& 0x28), t := s.t + 20 }
      else (wr w { s with f := r.2 } a r.1).tick 23
    else { s with bad := true }
  else if o &&& 0xC0 == 0x40 && o != 0x76 && z == 6 then
    let v := rd s a
    (((s.seen a).setReg y v).skip 1).tick 19
  else if o &&& 0xF8 == 0x70 && o != 0x76 then
    let v := s.reg z
    ((wr w s a v).skip 1).tick 19
  else if o &&& 0xC7 == 0x86 then
    let v := rd s a
    (((s.seen a).alu y v).skip 1).tick 19
  else if o == 0x21 then ((set s nn).skip 2).tick 14
  else if o == 0x22 then ((wr16 w s nn i).skip 2).tick 20
  else if o == 0x2A then
    let v := rd16 s nn
    ((set ((s.seen nn).seen (nn + 1)) v).skip 2).tick 20
  else if o == 0x23 then (set s (i + 1)).tick 10
  else if o == 0x2B then (set s (i - 1)).tick 10
  else if o == 0x34 then
    let v := rd s a
    ((wr w { s.seen a with f := incF s.f v } a (v + 1)).skip 1).tick 23
  else if o == 0x35 then
    let v := rd s a
    ((wr w { s.seen a with f := decF s.f v } a (v - 1)).skip 1).tick 23
  else if o == 0x36 then
    let v := rd s (s.pc + 1)
    ((wr w s a v).skip 2).tick 19
  else if o &&& 0xCF == 0x09 then
    let v := if y == 1 then s.bc else if y == 3 then s.de else if y == 5 then i else s.sp
    let f := addwF s.f i v
    (set { s with f := f } (i + v)).tick 15
  else if o == 0xE5 then (s.push w i).tick 15
  else if o == 0xE1 then
    let p := s.sp; let v := rd16 s p
    (set { (s.seen p).seen (p + 1) with sp := p + 2 } v).tick 14
  else if o == 0xE9 then { s with pc := i, t := s.t + 8 }
  else if o == 0xF9 then { s with sp := i, t := s.t + 10 }
  else { s with bad := true }

def daa (s : M) : M :=
  let a := s.a; let f := s.f
  let c1 : UInt8 := if f &&& 0x10 != 0 || a &&& 15 > 9 then 6 else 0
  let cy := f &&& 1 != 0 || a > 0x99
  let c := c1 ||| fl cy 0x60
  let r := if f &&& 2 != 0 then a - c else a + c
  { s with a := r, f := sz r ||| fl (par r) 4 ||| ((a ^^^ r) &&& 0x10) ||| (f &&& 2) ||| fl cy 1 }

def step (w : UInt32) (s : M) : M :=
  let op := rd s s.pc
  let s := (s.seen s.pc).skip 1
  let y := op >>> 3 &&& 7
  let z := op &&& 7
  if op < 0x40 then
    if z == 0 then
      if y == 0 then s.tick 4
      else if y == 1 then { s with a := s.a2, f := s.f2, a2 := s.a, f2 := s.f, t := s.t + 4 }
      else
        let d := sx (rd s s.pc)
        let s := s.skip 1
        if y == 2 then
          let b := s.b - 1
          if b != 0 then { s with b := b, pc := s.pc + d, t := s.t + 13 } else { s with b := b, t := s.t + 8 }
        else if y == 3 || cond s.f (y - 4) then { s with pc := s.pc + d, t := s.t + 12 } else s.tick 7
    else if z == 1 then
      if y &&& 1 == 1 then
        let v := if y == 1 then s.bc else if y == 3 then s.de else if y == 5 then s.hl else s.sp
        let x := s.hl
        ({ s with f := addwF s.f x v, t := s.t + 11 }).shl (x + v)
      else
        let v := rd16 s s.pc
        let s := (s.skip 2).tick 10
        if y == 0 then s.sbc v else if y == 2 then s.sde v else if y == 4 then s.shl v else { s with sp := v }
    else if z == 2 then
      if y == 0 then (wr w s s.bc s.a).tick 7
      else if y == 2 then (wr w s s.de s.a).tick 7
      else if y == 1 then let a := s.bc; { s.seen a with a := rd s a, t := s.t + 7 }
      else if y == 3 then let a := s.de; { s.seen a with a := rd s a, t := s.t + 7 }
      else
        let nn := rd16 s s.pc
        let s := s.skip 2
        if y == 4 then (wr16 w s nn s.hl).tick 16
        else if y == 5 then let v := rd16 s nn; (((s.seen nn).seen (nn + 1)).shl v).tick 16
        else if y == 6 then (wr w s nn s.a).tick 13
        else { s.seen nn with a := rd s nn, t := s.t + 13 }
    else if z == 3 then
      let k : UInt16 := if y &&& 1 == 1 then 0xFFFF else 1
      let s := s.tick 6
      if y < 2 then s.sbc (s.bc + k) else if y < 4 then s.sde (s.de + k) else if y < 6 then s.shl (s.hl + k) else { s with sp := s.sp + k }
    else if z == 4 then
      if y == 6 then
        let a := s.hl; let v := rd s a
        (wr w { s.seen a with f := incF s.f v } a (v + 1)).tick 11
      else let v := s.reg y; ({ s with f := incF s.f v, t := s.t + 4 }).setReg y (v + 1)
    else if z == 5 then
      if y == 6 then
        let a := s.hl; let v := rd s a
        (wr w { s.seen a with f := decF s.f v } a (v - 1)).tick 11
      else let v := s.reg y; ({ s with f := decF s.f v, t := s.t + 4 }).setReg y (v - 1)
    else if z == 6 then
      let v := rd s s.pc
      let s := s.skip 1
      if y == 6 then (wr w s s.hl v).tick 10 else (s.setReg y v).tick 7
    else
      let s := s.tick 4
      if y < 4 then
        let r := shift y s.a s.f
        { s with a := r.1, f := (s.f &&& 0xC4) ||| (r.1 &&& 0x28) ||| r.2 }
      else if y == 4 then daa s
      else if y == 5 then let r := ~~~s.a; { s with a := r, f := (s.f &&& 0xC5) ||| 0x12 ||| (r &&& 0x28) }
      else if y == 6 then { s with f := (s.f &&& 0xC4) ||| 1 ||| (s.a &&& 0x28) }
      else { s with f := (s.f &&& 0xC4) ||| (if s.f &&& 1 == 1 then 0x10 else 1) ||| (s.a &&& 0x28) }
  else if op < 0x80 then
    if op == 0x76 then { s with halted := true, t := s.t + 4 }
    else if z == 6 then let a := s.hl; let v := rd s a; ((s.seen a).setReg y v).tick 7
    else if y == 6 then (wr w s s.hl (s.reg z)).tick 7
    else (s.setReg y (s.reg z)).tick 4
  else if op < 0xC0 then
    if z == 6 then let a := s.hl; let v := rd s a; ((s.seen a).alu y v).tick 7 else (s.alu y (s.reg z)).tick 4
  else
    let p := s.sp
    if op == 0xCB then
      let o := rd s s.pc
      let s := s.skip 1
      if o &&& 7 == 6 then
        let a := s.hl
        let r := cb o (rd s a) s.f
        let s := { s.seen a with f := r.2 }
        if o &&& 0xC0 == 0x40 then s.tick 12 else (wr w s a r.1).tick 15
      else
        let r := cb o (s.reg (o &&& 7)) s.f
        (({ s with f := r.2 }).setReg (o &&& 7) r.1).tick 8
    else if op == 0xED then stepED w s
    else if op == 0xDD then stepXY w false s
    else if op == 0xFD then stepXY w true s
    else if z == 0 then
      if cond s.f y then { (s.seen p).seen (p + 1) with pc := rd16 s p, sp := p + 2, t := s.t + 11 } else s.tick 5
    else if z == 1 then
      if y &&& 1 == 0 then
        let v := rd16 s p
        let s := { (s.seen p).seen (p + 1) with sp := p + 2, t := s.t + 10 }
        if y == 0 then s.sbc v else if y == 2 then s.sde v else if y == 4 then s.shl v else { s with a := hi v, f := lo v }
      else if y == 1 then { (s.seen p).seen (p + 1) with pc := rd16 s p, sp := p + 2, t := s.t + 10 }
      else if y == 3 then
        { s with b := s.b2, c := s.c2, d := s.d2, e := s.e2, h := s.h2, l := s.l2, b2 := s.b, c2 := s.c, d2 := s.d, e2 := s.e, h2 := s.h, l2 := s.l, t := s.t + 4 }
      else if y == 5 then { s with pc := s.hl, t := s.t + 4 }
      else { s with sp := s.hl, t := s.t + 6 }
    else if z == 2 then
      let nn := rd16 s s.pc
      if cond s.f y then { s with pc := nn, t := s.t + 10 } else (s.skip 2).tick 10
    else if z == 3 then
      if y == 0 then { s with pc := rd16 s s.pc, t := s.t + 10 }
      else if y == 4 then
        let v := rd16 s p; let x := s.hl
        ((wr16 w ((s.seen p).seen (p + 1)) p x).shl v).tick 19
      else if y == 5 then { s with d := s.h, e := s.l, h := s.d, l := s.e, t := s.t + 4 }
      else if y == 6 then { s with iff := false, t := s.t + 4 }
      else if y == 7 then { s with iff := true, t := s.t + 4 }
      else { s with bad := true }
    else if z == 4 then
      let nn := rd16 s s.pc
      let s := s.skip 2
      if cond s.f y then { s.push w s.pc with pc := nn }.tick 17 else s.tick 10
    else if z == 5 then
      if y &&& 1 == 0 then
        (s.push w (if y == 0 then s.bc else if y == 2 then s.de else if y == 4 then s.hl else u16 s.a s.f)).tick 11
      else
        let nn := rd16 s s.pc
        let s := s.skip 2
        { s.push w s.pc with pc := nn }.tick 17
    else if z == 6 then
      let v := rd s s.pc
      ((s.skip 1).alu y v).tick 7
    else { s.push w s.pc with pc := (op &&& 0x38).toUInt16 }.tick 11

/-! ### Points and frames -/
def bcd2 (v : UInt8) : Nat := (v >>> 4).toNat * 10 + (v &&& 15).toNat
/-- What the program adds to the score in its next instruction's block: the routine at 051C adds the three bytes at HL (lowest first, two decimal digits each) to the player's score;
it passes address 052B once for every addition, with HL on the first of the three bytes. -/
@[inline] def award (s : M) : Nat :=
  if s.pc == 0x052B && !s.halted then bcd2 (rd s s.hl) + 100 * bcd2 (rd s (s.hl + 1)) + 10000 * bcd2 (rd s (s.hl + 2)) else 0

/-- up to the end of the frame: the interrupt if one is waiting, else one instruction -/
def cycle (w : UInt32) : Nat → M → Nat → M × Nat
  | 0, s, p => ({ s with bad := true }, p)
  | n + 1, s, p =>
    if s.t < 50688 then
      if s.nmiWait then
        let s := { s with nmiWait := false, halted := false, t := s.t + 11 }
        cycle w n { s.push w s.pc with pc := 0x66 } p
      else if s.halted then cycle w n (s.tick 4) p
      else
        let q := award s
        cycle w n (step w s) (if q == 0 then p else p + q)
    else ({ s with t := s.t - 50688, nmiWait := s.nmiWait || s.nmiOn }, p)

/-- One frame with the given stick / jump byte and coin / start byte. State and points so far. -/
def frame (w : UInt32) (s : M × Nat) (i : UInt8 × UInt8) : M × Nat :=
  cycle w 60000 { s.1 with stick := i.1, coin := i.2 } s.2

/-- power-on with the program `rom` in 0000-3FFF and all RAM zero -/
def powerOn (rom : ByteArray) : M := { mem := rom ++ ByteArray.mk (Array.replicate (65536 - rom.size) 0) }

abbrev Input := UInt8 × UInt8
def play (w : UInt32) (s : M × Nat) (is : List Input) : M × Nat := is.foldl (frame w) s
end DKL
