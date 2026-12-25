import Barn.Rules
/-!
# The console as a machine

6507 (every bus access is one cycle), RIOT timer and RAM, and the part of the TIA that this cartridge can notice: the
beam, WSYNC, horizontal motion, the two players with their sizes, the playfield, and the two collision latches that the
game reads (player 0 with the playfield, player 0 with player 1).  It is the C emulator `tools/tables/emu.h`, `cpu.h`
written again in Lean; colours, sound, missiles and the ball are left out, because the game never branches on them.

Nothing is proved about this file.  It gives `Follows` in `Cart/Link.lean` a precise meaning, and `linkcheck` runs it
next to the rules.
-/
namespace Barn

structure Player where
  c : Nat := 0          -- position counter, 0 to 159
  on : Bool := false    -- being drawn
  rc : Int := 0         -- clocks since the first pixel
  sc : Nat := 0         -- bit being drawn
  div : Nat := 1        -- clocks a bit
  pend : Nat := 1
  chg : Int := -1       -- clocks until a new size counts
  grp : Nat := 0
  nusiz : Nat := 0
  ref : Bool := false
  hm : Nat := 0
  moving : Bool := false
  grpN : Nat := 0
  grpD : Nat := 0
  hmN : Nat := 0
  hmD : Nat := 0
deriving Inhabited

structure Con where
  a : Nat := 0
  x : Nat := 0
  y : Nat := 0
  s : Nat := 0xFD
  fc : Bool := false
  fz : Bool := false
  fi : Bool := true
  fd : Bool := false
  fv : Bool := false
  fn : Bool := false
  pc : Nat := 0
  jam : Bool := false
  ram : ByteArray
  swcha : Nat := 0xFF
  swchb : Nat := 0x3F
  fire : Bool := false
  timer : Nat := 0
  sub : Nat := 0
  interval : Nat := 1024
  expired : Bool := false
  hctr : Nat := 0
  ext : Bool := false
  hmDelay : Nat := 0
  mvOn : Bool := false
  mvClk : Nat := 0
  p0 : Player := {}
  p1 : Player := {}
  pf : Nat := 0
  pf0 : Nat := 0
  pf1 : Nat := 0
  pf2 : Nat := 0
  ctrlpf : Nat := 0
  pfD : Nat := 0
  pfR : Nat := 0
  pfV : Nat := 0
  cxpf : Bool := false
  cxpp : Bool := false
  bus : Nat := 0        -- last byte on the data bus
  loose : Nat := 0      -- 0: bits that the TIA does not drive read as the last byte on the bus; else a random number for them
  chipA : Nat := 65536  -- address and value of the last read from the TIA
  chipV : Nat := 0

/-! ### Players -/

def pstart (c n : Nat) : Bool :=
  c == 156 || (c == 12 && (n == 1 || n == 3)) || (c == 28 && (n == 2 || n == 3 || n == 6)) || (c == 60 && (n == 4 || n == 6))

def Player.tick (p : Player) : Player :=
  let c' := if p.c = 159 then 0 else p.c + 1
  if pstart p.c (p.nusiz % 8) then { p with on := true, rc := -5, sc := 0, c := c' }
  else if p.on then
    let rc := p.rc + 1
    let sc := if (if p.div = 1 then rc > 0 else rc > 1 ∧ (rc - 1) % p.div = 0) then p.sc + 1 else p.sc
    let low : Int := if p.div = 1 then 0 else 1
    let run := low ≤ rc ∧ 0 ≤ p.chg
    { p with rc := rc, sc := sc, div := if run ∧ p.chg = 0 then p.pend else p.div, chg := if run then p.chg - 1 else p.chg,
             on := sc ≤ 7, c := c' }
  else { p with c := c' }

def Player.pixel (p : Player) : Bool :=
  p.on && (if p.div = 1 then 0 ≤ p.rc else 1 ≤ p.rc) && p.grp.testBit (if p.ref then p.sc else 7 - p.sc)

/-- A new size, possibly while the player is being drawn (as Stella has it). -/
def Player.size (p : Player) (v : Nat) (blank : Bool) : Player :=
  let n := v % 8
  let old := p.nusiz % 8
  let want := if n = 5 then 2 else if n = 7 then 4 else 1
  let p := { p with nusiz := v, pend := want }
  let p := if !p.on && pstart ((p.c + 159) % 160) n then { p with on := true, rc := -5, sc := 0 } else p
  let p := if n ≠ old ∧ p.on ∧ p.rc + 5 < 2 ∧ !pstart (((p.c : Int) - p.rc - 5 + 159 + 160) % 160).toNat n then { p with on := false } else p
  let d := p.div
  if want = d then p
  else if !p.on then { p with div := want }
  else
    let k := p.rc + 5
    let lim : Int := if blank then 4 else 3
    if d = 1 then if k < lim then { p with div := want } else { p with chg := if blank then (if k < 5 then 1 else 0) else 1 }
    else if want = 1 then
      if k < lim + 2 then { p with div := 1, rc := if lim ≤ k then p.rc - 1 else p.rc }
      else { p with chg := if blank then 0 else 1 }
    else if p.rc < 1 ∨ (blank ∧ p.rc % d = 1) then { p with div := want }
    else { p with chg := d - (p.rc - 1) % d }

/-- Writes to graphics and motion registers count two or three clocks later. -/
def Player.late (p : Player) : Player :=
  let p := if p.grpD = 0 then p else { p with grpD := p.grpD - 1, grp := if p.grpD = 1 then p.grpN else p.grp }
  if p.hmD = 0 then p else { p with hmD := p.hmD - 1, hm := if p.hmD = 1 then p.hmN else p.hm }

/-! ### One colour clock -/

def field (pf0 pf1 pf2 : Nat) : Nat :=
  (List.range 4).foldl (fun v i => if pf0.testBit (4 + i) then v ||| 1 <<< i else v) 0 |||
  (List.range 8).foldl (fun v i => if pf1.testBit (7 - i) then v ||| 1 <<< (4 + i) else v) 0 |||
  (List.range 8).foldl (fun v i => if pf2.testBit i then v ||| 1 <<< (12 + i) else v) 0

def Con.setPf (m : Con) : Con :=
  let m := if m.pfR = 0 then { m with pf0 := m.pfV } else if m.pfR = 1 then { m with pf1 := m.pfV } else { m with pf2 := m.pfV }
  { m with pf := field m.pf0 m.pf1 m.pf2 }

def Con.blank (m : Con) : Bool := m.hctr < if m.ext then 76 else 68

/-- Horizontal motion of one player: does it still move, and the player. -/
def motion (clk : Nat) (blank : Bool) (p : Player) : Player :=
  let p := if clk = (p.hm / 16) ^^^ 8 then { p with moving := false } else p
  if p.moving && blank then p.tick else p

def Con.clock (m : Con) : Con :=
  let m : Con := if m.hmDelay = 0 then m
    else if m.hmDelay = 1 then
      { m with hmDelay := 0, mvClk := 0, mvOn := true, p0 := { m.p0 with moving := true }, p1 := { m.p1 with moving := true },
               ext := m.ext || m.hctr < 68 }
    else { m with hmDelay := m.hmDelay - 1 }
  let m : Con := { m with p0 := m.p0.late, p1 := m.p1.late }
  let m : Con := if m.pfD = 0 then m else if m.pfD = 1 then { m with pfD := 0 }.setPf else { m with pfD := m.pfD - 1 }
  let blank := m.blank
  let m : Con := if m.mvOn && m.hctr % 4 = 0 then
      let a := motion m.mvClk blank m.p0
      let b := motion m.mvClk blank m.p1
      { m with p0 := a, p1 := b, mvClk := m.mvClk + 1, mvOn := m.mvClk + 1 ≤ 15 && (a.moving || b.moving) }
    else m
  let m : Con := if blank then m
    else
      let hit := m.p0.pixel
      let q : Nat := (m.hctr - 68) / 4
      let q : Nat := if q < 20 then q else if m.ctrlpf % 2 = 1 then 39 - q else q - 20
      { m with cxpp := m.cxpp || (hit && m.p1.pixel), cxpf := m.cxpf || (hit && m.pf.testBit q), p0 := m.p0.tick, p1 := m.p1.tick }
  if m.hctr = 227 then { m with hctr := 0, ext := false } else { m with hctr := m.hctr + 1 }

/-- One processor cycle: three colour clocks and one step of the timer. -/
def Con.tick (m : Con) : Con :=
  let m := m.clock.clock.clock
  if m.expired then { m with timer := (m.timer + 255) % 256 }
  else if m.sub = 0 then
    if m.timer = 0 then { m with sub := m.interval - 1, timer := 255, expired := true }
    else { m with sub := m.interval - 1, timer := m.timer - 1 }
  else { m with sub := m.sub - 1 }

/-! ### The bus -/

/-- `rom a`: the byte at address `a` of the cartridge, 0 to 4095. -/
abbrev Rom := Nat → Nat

/-- The TIA drives only bit 7 (and 6) of what is read from it; the other six are what the bus still holds, or noise. -/
def Con.tia (m : Con) (a v : Nat) : Nat × Con :=
  let low := if m.loose = 0 then m.bus % 64 else m.loose / 65536 % 64
  (v + low, { m with loose := if m.loose = 0 then 0 else (m.loose * 1103515245 + 12345) % 2147483648 ||| 1, chipA := a, chipV := v + low })

def Con.rdBus (rom : Rom) (m : Con) (a : Nat) : Nat × Con :=
  let m := m.tick
  let a := a % 8192
  if 4096 ≤ a then (rom (a % 4096), m)
  else if a / 128 % 2 = 0 then
    m.tia a (match a % 16 with
      | 2 => if m.cxpf then 128 else 0
      | 7 => if m.cxpp then 128 else 0
      | 12 => if m.fire then 0 else 128
      | 13 => 128
      | _ => 0)
  else if a / 512 % 2 = 0 then ((m.ram.get! (a % 128)).toNat, m)
  else if a / 4 % 2 = 0 then ((if a % 4 = 0 then m.swcha else if a % 4 = 2 then m.swchb else 0), m)
  else if a % 2 = 1 then ((if m.expired then 128 else 0), m)
  else if m.expired then (m.timer, { m with expired := false, sub := m.interval - 1 })
  else (m.timer, m)

def Con.rd (rom : Rom) (m : Con) (a : Nat) : Nat × Con :=
  let (v, m) := m.rdBus rom a
  (v, { m with bus := v })

/-- The processor stands still until the line ends. -/
def Con.wsync : Nat → Con → Con
  | 0, m => m
  | n + 1, m => if m.hctr = 0 then m else Con.wsync n m.tick

def Con.place (m : Con) (p : Player) : Player :=
  let c := if m.blank then (if 73 ≤ m.hctr then 158 else 159) else 157
  { p with c := c, rc := if p.on && p.rc < -1 then (c : Int) - 162 else p.rc }

def Con.wr (m : Con) (a v : Nat) : Con :=
  let m := { m.tick with bus := v }
  let a := a % 8192
  if 4096 ≤ a then m
  else if a / 128 % 2 = 1 then
    if a / 512 % 2 = 0 then { m with ram := m.ram.set! (a % 128) v.toUInt8 }
    else if a / 4 % 2 = 1 ∧ a / 16 % 2 = 1 then
      { m with interval := (match a % 4 with | 0 => 1 | 1 => 8 | 2 => 64 | _ => 1024), timer := v, sub := 0, expired := false }
    else m
  else match a % 64 with
    | 0x02 => m.wsync 300
    | 0x04 => { m with p0 := m.p0.size v m.blank }
    | 0x05 => { m with p1 := m.p1.size v m.blank }
    | 0x0A => { m with ctrlpf := v }
    | 0x0B => { m with p0 := { m.p0 with ref := v.testBit 3 } }
    | 0x0C => { m with p1 := { m.p1 with ref := v.testBit 3 } }
    | 0x0D | 0x0E | 0x0F =>
      let m := if m.pfD = 0 then m else m.setPf
      { m with pfR := a % 64 - 0x0D, pfV := v, pfD := 3 }
    | 0x10 => { m with p0 := m.place m.p0 }
    | 0x11 => { m with p1 := m.place m.p1 }
    | 0x1B => { m with p0 := { m.p0 with grpN := v, grpD := 2 } }
    | 0x1C => { m with p1 := { m.p1 with grpN := v, grpD := 2 } }
    | 0x20 => { m with p0 := { m.p0 with hmN := v / 16 * 16, hmD := 3 } }
    | 0x21 => { m with p1 := { m.p1 with hmN := v / 16 * 16, hmD := 3 } }
    | 0x2A => { m with hmDelay := 7 }
    | 0x2B => { m with p0 := { m.p0 with hmN := 0, hmD := 3 }, p1 := { m.p1 with hmN := 0, hmD := 3 } }
    | 0x2C => { m with cxpf := false, cxpp := false }
    | _ => m

/-! ### The processor -/

section
variable (rom : Rom)

def Con.nz (m : Con) (v : Nat) : Con := { m with fz := v == 0, fn := 128 ≤ v }

/-- Next byte of the program. -/
def Con.fetch (m : Con) : Nat × Con := ({ m with pc := (m.pc + 1) % 65536 } : Con).rd rom m.pc

def Con.dummy (m : Con) (a : Nat) : Con := (m.rd rom a).2

def Con.adc (m : Con) (b : Nat) : Con :=
  let a := m.a
  let c := m.fc.toNat
  let over (r : Nat) : Bool := a.testBit 7 == b.testBit 7 && a.testBit 7 != r.testBit 7
  if m.fd then
    let l := a % 16 + b % 16 + c
    let l := if 9 < l then (l + 6) % 16 + 16 else l
    let h := a / 16 * 16 + b / 16 * 16 + l
    let r := if 160 ≤ h then h + 96 else h
    { m with fz := (a + b + c) % 256 == 0, fn := h.testBit 7, fv := over h, fc := 256 ≤ r, a := r % 256 }
  else
    let r := a + b + c
    { m.nz (r % 256) with fv := over r, fc := 256 ≤ r, a := r % 256 }

def Con.sbc (m : Con) (b : Nat) : Con :=
  let bin := m.adc (255 - b)
  if m.fd then
    let a : Int := m.a
    let b : Int := b
    let c : Int := if m.fc then 0 else 1
    let r := a - b - c
    let l := a % 16 - b % 16 - c
    let l := if l < 0 then (l - 6) % 16 - 16 else l
    let h := a / 16 * 16 - b / 16 * 16 + l
    let h := if h < 0 then h - 96 else h
    let r8 := (r % 256).toNat
    { m.nz r8 with fv := m.a.testBit 7 != b.toNat.testBit 7 && m.a.testBit 7 != r8.testBit 7, fc := 0 ≤ r, a := (h % 256).toNat }
  else bin

def Con.cmp (m : Con) (r b : Nat) : Con := { m.nz ((r + 256 - b) % 256) with fc := b ≤ r }

/-- Shifts (0 to 3) and counting (6 down, 7 up). -/
def Con.alu (m : Con) (k v : Nat) : Nat × Con :=
  let c := m.fc.toNat
  let (r, f) := match k with
    | 0 => (2 * v % 256, v.testBit 7)
    | 1 => ((2 * v + c) % 256, v.testBit 7)
    | 2 => (v / 2, v.testBit 0)
    | 3 => (v / 2 + 128 * c, v.testBit 0)
    | 6 => ((v + 255) % 256, m.fc)
    | _ => ((v + 1) % 256, m.fc)
  (r, { m.nz r with fc := f })

/-- Effective address for the addressing modes; `w`: write or read-modify-write. -/
inductive Mode | zp | zpx | zpy | abs | absx | absy | izx | izy | imm

def Con.index (m : Con) (b i : Nat) (w : Bool) : Nat × Con :=
  let e := (b + i) % 65536
  (e, if w || e / 256 != b / 256 then m.dummy rom (b / 256 * 256 + e % 256) else m)

def Con.ea (m : Con) (md : Mode) (w : Bool) : Nat × Con :=
  match md with
  | .imm => (m.pc, { m with pc := (m.pc + 1) % 65536 })
  | .zp => m.fetch rom
  | .zpx => let (z, m) := m.fetch rom; ((z + m.x) % 256, m.dummy rom z)
  | .zpy => let (z, m) := m.fetch rom; ((z + m.y) % 256, m.dummy rom z)
  | .abs => let (l, m) := m.fetch rom; let (h, m) := m.fetch rom; (l + 256 * h, m)
  | .absx => let (l, m) := m.fetch rom; let (h, m) := m.fetch rom; m.index rom (l + 256 * h) m.x w
  | .absy => let (l, m) := m.fetch rom; let (h, m) := m.fetch rom; m.index rom (l + 256 * h) m.y w
  | .izx =>
    let (z, m) := m.fetch rom
    let m := m.dummy rom z
    let z := (z + m.x) % 256
    let (l, m) := m.rd rom z
    let (h, m) := m.rd rom ((z + 1) % 256)
    (l + 256 * h, m)
  | .izy =>
    let (z, m) := m.fetch rom
    let (l, m) := m.rd rom z
    let (h, m) := m.rd rom ((z + 1) % 256)
    m.index rom (l + 256 * h) m.y w

def Con.push (m : Con) (v : Nat) : Con := ({ m with s := (m.s + 255) % 256 } : Con).wr (256 + m.s) v
def Con.pull (m : Con) : Nat × Con := let s := (m.s + 1) % 256; ({ m with s := s } : Con).rd rom (256 + s)

def Con.load (m : Con) (md : Mode) : Nat × Con := let (e, m) := m.ea rom md false; m.rd rom e
def Con.store (m : Con) (md : Mode) (v : Nat) : Con := let (e, m) := m.ea rom md true; m.wr e v
def Con.rmw (m : Con) (k : Nat) (md : Mode) : Con :=
  let (e, m) := m.ea rom md true
  let (v, m) := m.rd rom e
  let m := m.wr e v
  let (r, m) := m.alu k v
  m.wr e r

def Con.branch (m : Con) (t : Bool) : Con :=
  let (o, m) := m.fetch rom
  if t then
    let m := m.dummy rom m.pc
    let n := (m.pc + o + if 128 ≤ o then 65280 else 0) % 65536
    let m := if n / 256 != m.pc / 256 then m.dummy rom (m.pc / 256 * 256 + n % 256) else m
    { m with pc := n }
  else m

def Con.status (m : Con) : Nat :=
  m.fc.toNat + 2 * m.fz.toNat + 4 * m.fi.toNat + 8 * m.fd.toNat + 48 + 64 * m.fv.toNat + 128 * m.fn.toNat
def Con.setStatus (m : Con) (p : Nat) : Con :=
  { m with fc := p.testBit 0, fz := p.testBit 1, fi := p.testBit 2, fd := p.testBit 3, fv := p.testBit 6, fn := p.testBit 7 }

def lda (m : Con) (v : Nat) : Con := { m.nz v with a := v }
def ldx (m : Con) (v : Nat) : Con := { m.nz v with x := v }
def ldy (m : Con) (v : Nat) : Con := { m.nz v with y := v }

/-- The eight operations of the regular quarter of the table. -/
def Con.group1 (m : Con) (op : Nat) : Con :=
  let md : Mode := match op / 4 % 8 with
    | 0 => .izx | 1 => .zp | 2 => .imm | 3 => .abs | 4 => .izy | 5 => .zpx | 6 => .absy | _ => .absx
  if op / 32 = 4 then m.store rom md m.a
  else
    let (v, m) := m.load rom md
    match op / 32 with
    | 0 => lda m (m.a ||| v)
    | 1 => lda m (m.a &&& v)
    | 2 => lda m (m.a ^^^ v)
    | 3 => m.adc v
    | 5 => lda m v
    | 6 => m.cmp m.a v
    | _ => m.sbc v

def Con.implied (m : Con) (f : Con → Con) : Con := f (m.dummy rom m.pc)
def Con.with (m : Con) (md : Mode) (f : Con → Nat → Con) : Con := let (v, m) := m.load rom md; f m v
def Con.bit (m : Con) (v : Nat) : Con := { m with fz := m.a &&& v == 0, fn := v.testBit 7, fv := v.testBit 6 }

/-- One instruction. -/
def Con.step (m : Con) : Con :=
  let (op, m) := m.fetch rom
  if op % 4 = 1 ∧ op ≠ 0x89 then m.group1 rom op
  else match op with
  | 0x06 => m.rmw rom 0 .zp | 0x16 => m.rmw rom 0 .zpx | 0x0E => m.rmw rom 0 .abs | 0x1E => m.rmw rom 0 .absx
  | 0x26 => m.rmw rom 1 .zp | 0x36 => m.rmw rom 1 .zpx | 0x2E => m.rmw rom 1 .abs | 0x3E => m.rmw rom 1 .absx
  | 0x46 => m.rmw rom 2 .zp | 0x56 => m.rmw rom 2 .zpx | 0x4E => m.rmw rom 2 .abs | 0x5E => m.rmw rom 2 .absx
  | 0x66 => m.rmw rom 3 .zp | 0x76 => m.rmw rom 3 .zpx | 0x6E => m.rmw rom 3 .abs | 0x7E => m.rmw rom 3 .absx
  | 0xC6 => m.rmw rom 6 .zp | 0xD6 => m.rmw rom 6 .zpx | 0xCE => m.rmw rom 6 .abs | 0xDE => m.rmw rom 6 .absx
  | 0xE6 => m.rmw rom 7 .zp | 0xF6 => m.rmw rom 7 .zpx | 0xEE => m.rmw rom 7 .abs | 0xFE => m.rmw rom 7 .absx
  | 0x0A => m.implied rom fun m => let (r, m) := m.alu 0 m.a; { m with a := r }
  | 0x2A => m.implied rom fun m => let (r, m) := m.alu 1 m.a; { m with a := r }
  | 0x4A => m.implied rom fun m => let (r, m) := m.alu 2 m.a; { m with a := r }
  | 0x6A => m.implied rom fun m => let (r, m) := m.alu 3 m.a; { m with a := r }
  | 0x24 => m.with rom .zp Con.bit | 0x2C => m.with rom .abs Con.bit
  | 0xE0 => m.with rom .imm fun m v => m.cmp m.x v
  | 0xE4 => m.with rom .zp fun m v => m.cmp m.x v
  | 0xEC => m.with rom .abs fun m v => m.cmp m.x v
  | 0xC0 => m.with rom .imm fun m v => m.cmp m.y v
  | 0xC4 => m.with rom .zp fun m v => m.cmp m.y v
  | 0xCC => m.with rom .abs fun m v => m.cmp m.y v
  | 0xA2 => m.with rom .imm ldx | 0xA6 => m.with rom .zp ldx | 0xB6 => m.with rom .zpy ldx
  | 0xAE => m.with rom .abs ldx | 0xBE => m.with rom .absy ldx
  | 0xA0 => m.with rom .imm ldy | 0xA4 => m.with rom .zp ldy | 0xB4 => m.with rom .zpx ldy
  | 0xAC => m.with rom .abs ldy | 0xBC => m.with rom .absx ldy
  | 0x86 => m.store rom .zp m.x | 0x96 => m.store rom .zpy m.x | 0x8E => m.store rom .abs m.x
  | 0x84 => m.store rom .zp m.y | 0x94 => m.store rom .zpx m.y | 0x8C => m.store rom .abs m.y
  | 0x4C => let (e, m) := m.ea rom .abs false; { m with pc := e }
  | 0x6C =>
    let (e, m) := m.ea rom .abs false
    let (l, m) := m.rd rom e
    let (h, m) := m.rd rom (e / 256 * 256 + (e + 1) % 256)
    { m with pc := l + 256 * h }
  | 0x20 =>
    let (l, m) := m.fetch rom
    let m := m.dummy rom (256 + m.s)
    let m := m.push (m.pc / 256)
    let m := m.push (m.pc % 256)
    let (h, m) := m.rd rom m.pc
    { m with pc := l + 256 * h }
  | 0x60 =>
    let m := (m.dummy rom m.pc).dummy rom (256 + m.s)
    let (l, m) := m.pull rom
    let (h, m) := m.pull rom
    let m := m.dummy rom (l + 256 * h)
    { m with pc := (l + 256 * h + 1) % 65536 }
  | 0x40 =>
    let m := (m.dummy rom m.pc).dummy rom (256 + m.s)
    let (p, m) := m.pull rom
    let m := m.setStatus p
    let (l, m) := m.pull rom
    let (h, m) := m.pull rom
    { m with pc := l + 256 * h }
  | 0x00 =>
    let (_, m) := m.fetch rom
    let m := m.push (m.pc / 256)
    let m := m.push (m.pc % 256)
    let m := m.push m.status
    let (l, m) := m.rd rom 0xFFFE
    let (h, m) := m.rd rom 0xFFFF
    { m with fi := true, pc := l + 256 * h }
  | 0x10 => m.branch rom !m.fn | 0x30 => m.branch rom m.fn | 0x50 => m.branch rom !m.fv | 0x70 => m.branch rom m.fv
  | 0x90 => m.branch rom !m.fc | 0xB0 => m.branch rom m.fc | 0xD0 => m.branch rom !m.fz | 0xF0 => m.branch rom m.fz
  | 0x18 => m.implied rom fun m => { m with fc := false }
  | 0x38 => m.implied rom fun m => { m with fc := true }
  | 0x58 => m.implied rom fun m => { m with fi := false }
  | 0x78 => m.implied rom fun m => { m with fi := true }
  | 0xB8 => m.implied rom fun m => { m with fv := false }
  | 0xD8 => m.implied rom fun m => { m with fd := false }
  | 0xF8 => m.implied rom fun m => { m with fd := true }
  | 0xAA => m.implied rom fun m => ldx m m.a
  | 0x8A => m.implied rom fun m => lda m m.x
  | 0xA8 => m.implied rom fun m => ldy m m.a
  | 0x98 => m.implied rom fun m => lda m m.y
  | 0xBA => m.implied rom fun m => ldx m m.s
  | 0x9A => m.implied rom fun m => { m with s := m.x }
  | 0xCA => m.implied rom fun m => ldx m ((m.x + 255) % 256)
  | 0x88 => m.implied rom fun m => ldy m ((m.y + 255) % 256)
  | 0xE8 => m.implied rom fun m => ldx m ((m.x + 1) % 256)
  | 0xC8 => m.implied rom fun m => ldy m ((m.y + 1) % 256)
  | 0xEA => m.implied rom id
  | 0x48 => m.implied rom fun m => m.push m.a
  | 0x08 => m.implied rom fun m => m.push m.status
  | 0x68 => let (v, m) := ((m.dummy rom m.pc).dummy rom (256 + m.s)).pull rom; lda m v
  | 0x28 => let (v, m) := ((m.dummy rom m.pc).dummy rom (256 + m.s)).pull rom; m.setStatus v
  | _ => { m with jam := true }

/-! ### Frames -/

/-- The place in the program where a new frame begins: just before the console switches are read. -/
def syncPc : Nat := 0xF5EA

/-- At least one instruction, then on until the next frame begins (after `fuel` instructions at the latest). -/
def Con.toSync : Nat → Con → Con
  | 0, m => m
  | n + 1, m =>
    let m := m.step rom
    if (m.pc ||| 0xE000) == syncPc then m else Con.toSync n m

/-- The keys and switches as the chips show them. -/
def Con.keys (m : Con) (i : Input) : Con :=
  { m with swcha := 0xFF - (if i.up then 0x10 else 0) - (if i.down then 0x20 else 0) - (if i.other then 0x40 else 0),
           swchb := 0x3F - (if i.reset then 1 else 0) + (if i.leftA then 0x40 else 0) + (if i.rightA then 0x80 else 0),
           fire := i.button }

def Con.frame (m : Con) (i : Input) : Con := (m.keys i).toSync rom 200000

/-- Power-on with the given contents of the 128 bytes of RAM, up to the first frame. -/
def Con.powerOn (ram : ByteArray) : Con := Con.toSync rom 200000 { ram := ram, pc := rom 0xFFC + 256 * rom 0xFFD }

/-- The console after `n` frames. -/
def Con.run (ram : ByteArray) (inp : Nat → Input) : Nat → Con
  | 0 => Con.powerOn rom ram
  | n + 1 => (Con.run ram inp n).frame rom (inp n)
end

/-! ### What is compared -/

def Con.cell (m : Con) (a : Nat) : Nat := (m.ram.get! (a - 0x80)).toNat

/-- The game's variables, read from the console's RAM. -/
def Con.view (m : Con) : List Nat :=
  let r := m.cell
  let left := if r 0xD3 = 0xAA then 0 else r 0xD3 / 16 * 10 + r 0xD3 % 16
  let lane (k : Nat) := [r (0xE8 + k), r (0xE0 + k) % 16, r (0xC2 + k), r (0xC5 + k), r (0xED + k), r (0xB1 + k) / 128, r (0xAC + k)]
  [r 0x81, r 0xCF % 2, if r 0xD1 = 0 then 0 else 1, r 0xB0 / 128, r 0xA8, r 0x8F, r 0xD5, r 0xD6, r 0xD8, r 0xD7, r 0xDA, r 0xD9,
    r 0xE8, r 0xDF, if r 0xF3 = 0 then 0 else 1, r 0xA4, r 0xB1 / 128, r 0xAC, r 0xAA, r 0xAB, r 0xD2, left, r 0xD0, r 0xA5, r 0xDC,
    r 0xF1, r 0xF2, r 0x90, r 0x91] ++ lane 1 ++ lane 2 ++ lane 3

/-- The same variables of the rules (their clock is a plain number and is left out). -/
def State.view (s : State) : List Nat :=
  let l (g : Lane) := [g.x, g.copy, g.num, g.typ, g.anim, g.hit.toNat, g.tmr]
  [s.f, s.on.toNat, s.over.toNat, s.fin.toNat, s.quiet, s.y, s.vy, s.vx, s.dx, s.dy, s.fx, s.fy, s.x0, s.xb, s.wide.toNat, s.idx,
    s.hit.toNat, s.tmr, s.kst, s.fall, s.cd, s.left, s.gf, s.gi, s.dc, s.f1, s.f2, s.pa, s.wa] ++ l s.g1 ++ l s.g2 ++ l s.g3

end Barn
