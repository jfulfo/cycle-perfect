import Mach.Eval
import Cart.Data
/-!
# The machine code and the rules: what is compared, and what is assumed about the chips

`Abs ram S` says that the console's RAM shows the state `S` of the rules (RAM cells are numbered from 0; cell `i` is address
`$80 + i`).  `Chips` is everything that is assumed about the TIA and the RIOT.
-/
namespace Barn.Code
open Barn Mach Mos Atari Sym

/-- States of the machine; `Barn.State` are states of the rules. -/
abbrev MS := Mach.Atari.State

/-- The place where a frame begins: just after the vertical sync, before the console switches are read. -/
abbrev mark : Nat := 0xF5EA

/-! ### The chips -/

/-- The three input registers show the keys `i`.  `K 256`: joysticks (`SWCHA`), `K 257`: console switches (`SWCHB`),
`K 258`: fire button (`INPT4`).  A joystick bit is 0 when pressed. -/
structure Shows (i : Input) (K : Nat → Nat) : Prop where
  up : K 256 / 16 % 2 = (!i.up).toNat
  down : K 256 / 32 % 2 = (!i.down).toNat
  any : K 256 = 255 ↔ (i.up = false ∧ i.down = false ∧ i.other = false)
  reset : K 257 % 2 = (!i.reset).toNat
  /-- Select is not pressed -/
  select : K 257 / 2 % 2 = 1
  leftA : K 257 / 64 % 2 = i.leftA.toNat
  rightA : K 257 / 128 % 2 = i.rightA.toNat
  button : K 258 / 128 % 2 = (!i.button).toNat
  byte : K 256 < 256 ∧ K 257 < 256 ∧ K 258 < 256

/-- Does the picture drawn from this RAM bring the plane and the building into contact?  Looked up in the two tables. -/
def buildingTouched (ram : Nat → Nat) : Bool :=
  if ram 0x73 ≠ 0 then decide (ram 0x5F < 184) && cart.barn (ram 0x0F) (ram 0x5F) (ram 0x10)
  else decide (ram 0x68 < 160) && ram 0x24 ≠ 0 && cart.kind (ram 0x24) == 3 && cart.mill (ram 0x0F) (ram 0x68) (ram 0x10) (ram 0x11)

/-- The same for the goose of lane `k`. -/
def gooseTouched (ram : Nat → Nat) (k : Nat) : Bool :=
  cart.goose k (ram 0x0F) (ram (0x68 + k)) (ram (0x60 + k) % 16 ≠ 0) (ram (0x6D + k) / 16) (ram 0x10)

/-- **Everything that is assumed about the TIA and the RIOT** while the keys are as in `K`:
* the joystick and switch registers and bit 7 of the fire button register hold still during a frame (the TIA does not drive the lower six bits
  of its registers: they are what the bus still holds, or noise, and may differ from read to read);
* there are four places in the program where a collision counts: at the end of each of the three goose lanes (`$F2DE` reads
  `CXPPMM`, `$F2F0` adds `CXP0FB`) and at the end of the building (`$F483`, `$F485`).  There bit 7 of the two latches together
  says what the contact tables say about the RAM at that moment.
Every other chip register may read anything at any time; in particular nothing is assumed about the timer. -/
structure Chips (K : Nat → Nat) (s : MS) (io : Io) : Prop where
  keys : Known K io
  goose : s.cpu.pc = 0xF2F0 → bit7 (s.cpu.a ||| io 0x02 % 256) = gooseTouched s.ram s.cpu.x
  building : s.cpu.pc = 0xF485 → bit7 (s.cpu.a ||| io 0x02 % 256) = buildingTouched s.ram

theorem chips_holds (K : Nat → Nat) : Holds (Chips K) K := fun _ _ h => h.keys

/-! ### RAM and rules -/

/-- The game's clock (four cells: minutes, seconds, hundredths, and a fraction) after `n` frames of play. -/
def tickClock (c : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  let d := (c.2.2.2 + 171) % 256
  let k := (Nat.ble 256 (c.2.2.2 + 171)).toNat
  let h := daddVal 1 c.2.2.1 k
  let k := (daddCarry 1 c.2.2.1 k).toNat
  let s := daddVal c.2.1 0 k
  if s < 0x60 then (c.1, s, h, d) else ((c.1 + 1) % 256, 0, h, d)

def clock : Nat → Nat × Nat × Nat × Nat
  | 0 => (0, 0, 0, 0)
  | n + 1 => tickClock (clock n)

def bcd (n : Nat) : Nat := n / 10 * 16 + n % 10

structure LaneAbs (ram : Nat → Nat) (k : Nat) (g : Lane) : Prop where
  x : ram (0x68 + k) = g.x
  copy : ram (0x60 + k) % 16 = g.copy
  num : ram (0x42 + k) = g.num
  typ : ram (0x45 + k) = g.typ
  anim : ram (0x6D + k) = g.anim
  hit : ram (0x31 + k) / 128 = g.hit.toNat
  tmr : ram (0x2C + k) = g.tmr
  xR : g.x ≤ 162
  copyR : g.copy = 0 ∨ g.copy = 4
  numR : g.num < 4
  typR : g.typ = 0 ∨ g.typ = 4

/-- **The RAM shows the state `S`.** -/
structure Abs (ram : Nat → Nat) (S : Barn.State) : Prop where
  mode : ram 0x00 = 0
  seed : ram 0x02 ≠ 0
  f : ram 0x01 = S.f
  on : ram 0x4F = S.on.toNat
  over : S.over = decide (ram 0x51 ≠ 0)
  fin : ram 0x30 = if S.fin then 255 else 0
  time : S.over = false → (ram 0x35, ram 0x36, ram 0x37, ram 0x38) = clock S.time
  timeR : S.time ≤ timeLimit
  quiet : ram 0x28 = S.quiet
  y : ram 0x0F = S.y
  vy : ram 0x55 = S.vy
  vx : ram 0x56 = S.vx
  dx : ram 0x58 = S.dx
  dy : ram 0x57 = S.dy
  fx : ram 0x5A = S.fx
  fy : ram 0x59 = S.fy
  x0 : ram 0x68 = S.x0
  xb : ram 0x5F = S.xb
  wide : S.wide = decide (ram 0x73 ≠ 0)
  idx : ram 0x24 = S.idx
  hit : ram 0x31 / 128 = S.hit.toNat
  tmr : ram 0x2C = S.tmr
  kst : ram 0x2A = S.kst
  fall : ram 0x2B = S.fall
  cd : ram 0x52 = S.cd
  left : S.over = false → ram 0x53 = bcd S.left
  leftR : S.left ≤ 10
  gf : ram 0x50 = S.gf
  gi : ram 0x25 = S.gi
  dc : ram 0x5C = S.dc
  f1 : ram 0x71 = S.f1
  f2 : ram 0x72 = S.f2
  pa : ram 0x10 = S.pa
  wa : ram 0x11 = S.wa
  yR : S.y ≤ 200
  vyR : S.vy ≤ 23
  vxR : S.vx ≤ 37
  fxR : S.fx < 16
  fyR : S.fy < 16
  paR : S.pa < 3
  waR : S.wa < 3
  idxR : S.idx < 64
  g1 : LaneAbs ram 1 S.g1
  g2 : LaneAbs ram 2 S.g2
  g3 : LaneAbs ram 3 S.g3

/-- All cells that `Abs` looks at, except the four contact flags. -/
def keep0 : List Nat :=
  [0, 1, 2, 0x0F, 0x10, 0x11, 0x24, 0x25, 0x28, 0x2A, 0x2B, 0x2C, 0x2D, 0x2E, 0x2F, 0x30, 0x35, 0x36, 0x37, 0x38,
   0x43, 0x44, 0x45, 0x46, 0x47, 0x48, 0x4F, 0x50, 0x51, 0x52, 0x53, 0x55, 0x56, 0x57, 0x58, 0x59, 0x5A, 0x5C, 0x5F, 0x68, 0x69, 0x6A, 0x6B,
   0x6E, 0x6F, 0x70, 0x71, 0x72, 0x73]
def hits : List Nat := [0x31, 0x32, 0x33, 0x34]
/-- Only the low half of these three matters. -/
def copies : List Nat := [0x61, 0x62, 0x63]
def keep : List Nat := copies ++ (hits ++ keep0)

theorem LaneAbs.congr {ram ram' : Nat → Nat} {k : Nat} {g : Lane} (A : LaneAbs ram k g) (h : ∀ i, i ∈ [0x68 + k, 0x42 + k, 0x45 + k, 0x6D + k, 0x31 + k, 0x2C + k] → ram' i = ram i)
    (hc : ram' (0x60 + k) % 16 = ram (0x60 + k) % 16) : LaneAbs ram' k g := by
  simp only [List.forall_mem_cons] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ := h
  exact ⟨h1.trans A.x, hc.trans A.copy, h2.trans A.num, h3.trans A.typ, h4.trans A.anim, by rw [h5]; exact A.hit, h6.trans A.tmr,
    A.xR, A.copyR, A.numR, A.typR⟩

theorem Abs.congr' {ram ram' : Nat → Nat} {S : Barn.State} (A : Abs ram S) (h : Agree (hits ++ keep0) ram ram')
    (hc : ∀ k, k ∈ [1, 2, 3] → ram' (0x60 + k) % 16 = ram (0x60 + k) % 16) : Abs ram' S := by
  have e : ∀ i, memN (hits ++ keep0) i = true → ram' i = ram i := fun i hi => h i (memN_mem hi)
  constructor
  case time => intro ho; rw [e 0x35 rfl, e 0x36 rfl, e 0x37 rfl, e 0x38 rfl]; exact A.time ho
  case left => intro ho; rw [e 0x53 rfl]; exact A.left ho
  case over => rw [e 0x51 rfl]; exact A.over
  case wide => rw [e 0x73 rfl]; exact A.wide
  case hit => rw [e 0x31 rfl]; exact A.hit
  case seed => rw [e 2 rfl]; exact A.seed
  case g1 => exact A.g1.congr (by intro i hi; exact e i (by revert i; decide)) (hc 1 (by decide))
  case g2 => exact A.g2.congr (by intro i hi; exact e i (by revert i; decide)) (hc 2 (by decide))
  case g3 => exact A.g3.congr (by intro i hi; exact e i (by revert i; decide)) (hc 3 (by decide))
  all_goals first
    | exact A.timeR | exact A.leftR | exact A.yR | exact A.vyR | exact A.vxR | exact A.fxR | exact A.fyR | exact A.paR | exact A.waR | exact A.idxR
    | exact (e _ rfl).trans A.mode | exact (e _ rfl).trans A.f | exact (e _ rfl).trans A.on | exact (e _ rfl).trans A.fin
    | exact (e _ rfl).trans A.quiet | exact (e _ rfl).trans A.y | exact (e _ rfl).trans A.vy | exact (e _ rfl).trans A.vx
    | exact (e _ rfl).trans A.dx | exact (e _ rfl).trans A.dy | exact (e _ rfl).trans A.fx | exact (e _ rfl).trans A.fy
    | exact (e _ rfl).trans A.x0 | exact (e _ rfl).trans A.xb | exact (e _ rfl).trans A.idx | exact (e _ rfl).trans A.tmr
    | exact (e _ rfl).trans A.kst | exact (e _ rfl).trans A.fall | exact (e _ rfl).trans A.cd | exact (e _ rfl).trans A.gf
    | exact (e _ rfl).trans A.gi | exact (e _ rfl).trans A.dc | exact (e _ rfl).trans A.f1 | exact (e _ rfl).trans A.f2
    | exact (e _ rfl).trans A.pa | exact (e _ rfl).trans A.wa

theorem Abs.over' {ram : Nat → Nat} {S : Barn.State} (A : Abs ram S) : (S.over = false ∧ ram 0x51 = 0) ∨ (S.over = true ∧ ram 0x51 ≠ 0) := by
  rw [A.over]
  by_cases h : ram 0x51 = 0
  · exact .inl ⟨by simp [h], h⟩
  · exact .inr ⟨by simp [h], h⟩

theorem Abs.congr {ram ram' : Nat → Nat} {S : Barn.State} (A : Abs ram S) (h : Agree keep ram ram') : Abs ram' S :=
  A.congr' (fun i hi => h i (List.mem_append.mpr (.inr hi)))
    fun k hk => by rw [h (0x60 + k) (List.mem_append.mpr (.inl (by revert k; decide)))]

/-! ### Program points -/

/-- "Program counter `pc`, stack empty, binary mode; anything else unknown." -/
def at' (pc : Nat) : SState :=
  { a := none, x := none, y := none, sp := some (.lit 255), pc := pc, c := none, z := none
    d := some (.lit 0), n := none, v := none, cells := [], facts := [] }

/-- Symbolic run of the cartridge to one of the program points `l`. -/
abbrev go (l : List Nat) (σ : SState) : Option (List SState) := Mach.Sym.run rom mark (memN l) 5000 σ

/-! ### What conditions mean -/

theorem isZero_1 {a : Nat} : (Mos.isZero a).toNat = 1 ↔ a = 0 := by
  unfold Mos.isZero; cases a <;> simp [Nat.beq]
theorem isZero_0 {a : Nat} : (Mos.isZero a).toNat = 0 ↔ a ≠ 0 := by
  unfold Mos.isZero; cases a <;> simp [Nat.beq]
theorem bit7_n (a : Nat) : (Mos.bit7 a).toNat = a / 128 % 2 := by
  unfold Mos.bit7; have : a / 128 % 2 = 0 ∨ a / 128 % 2 = 1 := by omega
  rcases this with h | h <;> rw [h] <;> decide
theorem bit6_n (a : Nat) : (Mos.bit6 a).toNat = a / 64 % 2 := by
  unfold Mos.bit6; have : a / 64 % 2 = 0 ∨ a / 64 % 2 = 1 := by omega
  rcases this with h | h <;> rw [h] <;> decide
theorem bit0_n (a : Nat) : (Mos.bit0 a).toNat = a % 2 := by
  unfold Mos.bit0; have : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases this with h | h <;> rw [h] <;> decide
theorem ble_1 {a b : Nat} : (Nat.ble a b).toNat = 1 ↔ a ≤ b := by
  constructor
  · intro h; exact Nat.le_of_ble_eq_true (toNat_true h)
  · intro h; rw [Nat.ble_eq_true_of_le h]; rfl
theorem ble_0 {a b : Nat} : (Nat.ble a b).toNat = 0 ↔ b < a := by
  constructor
  · intro h; have := toNat_false h
    exact Nat.lt_of_not_le fun hh => by rw [Nat.ble_eq_true_of_le hh] at this; cases this
  · intro h
    cases hh : Nat.ble a b with
    | false => rfl
    | true => exact absurd (Nat.le_of_ble_eq_true hh) (by omega)
theorem and_1 (a : Nat) : a &&& 1 = a % 2 := Nat.and_two_pow_sub_one_eq_mod a 1
theorem and_3 (a : Nat) : a &&& 3 = a % 4 := Nat.and_two_pow_sub_one_eq_mod a 2
theorem and_7 (a : Nat) : a &&& 7 = a % 8 := Nat.and_two_pow_sub_one_eq_mod a 3
theorem and_15 (a : Nat) : a &&& 15 = a % 16 := Nat.and_two_pow_sub_one_eq_mod a 4
theorem and_31 (a : Nat) : a &&& 31 = a % 32 := Nat.and_two_pow_sub_one_eq_mod a 5
theorem and_63 (a : Nat) : a &&& 63 = a % 64 := Nat.and_two_pow_sub_one_eq_mod a 6
theorem shr0 (a : Nat) : Mos.shr a 0 = a / 2 := by unfold Mos.shr; omega
theorem shr1 (a : Nat) : Mos.shr a 1 = a / 2 + 128 := by unfold Mos.shr; omega
theorem shl0 (a : Nat) : Mos.shl a 0 = 2 * a % 256 := by unfold Mos.shl; omega

theorem xor15_and3 (a : Nat) : (a ^^^ 15) % 4 = 3 - a % 4 := by
  rw [show (4 : Nat) = 2 ^ 2 from rfl, Nat.xor_mod_two_pow]
  have : a % 2 ^ 2 < 4 := Nat.mod_lt _ (by decide)
  generalize a % 2 ^ 2 = b at this
  revert b; decide

/-- Turn symbolic values into arithmetic. -/
macro "sem" " at " h:ident : tactic => `(tactic|
  simp only [Needs, Sets, E.ev, U.ev, B.ev, T.ev, env, Nat.reduceLT, reduceIte, isZero_1, isZero_0, bit7_n, bit6_n, bit0_n,
    Mos.cmpCarry, Mos.addCarry, Mos.subCarry, ble_1, ble_0, and_1, and_3, and_7, and_15, and_31, and_63, shr0, shr1, shl0,
    xor15_and3, Nat.add_zero, Mos.addVal, Mos.subVal, Mos.cmpDiff, Mos.inc, Mos.dec, and_true, true_and] at $h:ident)

/-! ### The cartridge's tables -/

theorem tab_anim {i : Nat} (h : i < 8) : romByte rom ((0xFEBA + i) % 4096) = cart.gooseAnim i := by
  rw [show (0xFEBA + i) % 4096 = 0xEBA + i by omega]; rfl

/-- The start of a symbolic run describes a machine state of which only the program point is known. -/
theorem SRel.weaken {K ram : Nat → Nat} {σ : SState} {s : MS} (h : SRel rom (env K ram) σ s) : s.cpu.pc = σ.pc := h.pc

open Lean in
/-- For each part of `Abs`: its name, and whether it is about RAM cells (0: no, 1: one cell equals a field, 2: special). -/
def absParts : List (Name × Nat) :=
  [(`mode, 1), (`seed, 2), (`f, 1), (`on, 1), (`over, 3), (`fin, 1), (`time, 4), (`timeR, 0), (`quiet, 1), (`y, 1), (`vy, 1), (`vx, 1),
   (`dx, 1), (`dy, 1), (`fx, 1), (`fy, 1), (`x0, 1), (`xb, 1), (`wide, 5), (`idx, 1), (`hit, 6), (`tmr, 1), (`kst, 1), (`fall, 1),
   (`cd, 1), (`left, 7), (`leftR, 0), (`gf, 1), (`gi, 1), (`dc, 1), (`f1, 1), (`f2, 1), (`pa, 1), (`wa, 1), (`yR, 0), (`vyR, 0), (`vxR, 0),
   (`fxR, 0), (`fyR, 0), (`paR, 0), (`waR, 0), (`idxR, 0), (`g1, 11), (`g2, 12), (`g3, 13)]

open Lean Elab Tactic in
/-- `keep_abs A e but x y`: proves `Abs t.ram S'` from `A : Abs s.ram S`, where `e` says which cells still hold what they did, and
leaves the parts `x`, `y` as goals, in the order of the structure. -/
elab "keep_abs" A:ident e:ident "but" l:ident* : tactic => do
  let names := l.toList.map (·.getId)
  let args ← absParts.mapM fun (n, k) => do
    let fld : Term := ⟨mkIdent (`Barn.Code.Abs ++ n)⟩
    if names.contains n then `(?_) else
    match k with
    | 0 => `(have h := $fld $A; h)
    | 1 => `(Eq.trans ($e _ rfl) (have h := $fld $A; h))
    | 2 => `(by rw [$e:ident 0x02 rfl]; have h := $fld $A; exact h)
    | 3 => `(by rw [$e:ident 0x51 rfl]; have h := $fld $A; exact h)
    | 4 => `(fun ho => by rw [$e:ident 0x35 rfl, $e:ident 0x36 rfl, $e:ident 0x37 rfl, $e:ident 0x38 rfl]; have h := $fld $A; exact h ho)
    | 5 => `(by rw [$e:ident 0x73 rfl]; have h := $fld $A; exact h)
    | 6 => `(by rw [$e:ident 0x31 rfl]; have h := $fld $A; exact h)
    | 7 => `(fun ho => by rw [$e:ident 0x53 rfl]; have h := $fld $A; exact h ho)
    | k => `(have h := $fld $A; LaneAbs.congr h (fun i hi => $e i (by revert i; decide)) (by rw [$e:ident (0x60 + $(quote (k - 10))) rfl]))
  let args := args.toArray
  evalTactic (← `(tactic| refine Abs.mk $args*))

/-- All legal executions from `s` get to `P` before the next frame begins. -/
abbrev Go (K : Nat → Nat) (P : MS → Prop) (s : MS) : Prop := Leads rom (Chips K) mark P s
/-- The same after one more instruction. -/
abbrev Then (K : Nat → Nat) (P : MS → Prop) (s : MS) : Prop := After rom (Chips K) mark P s

theorem Then.go {K : Nat → Nat} {P : MS → Prop} {s : MS} {σ : SState} {ρ : Nat → Nat} (h : Then K P s) (hs : SRel rom ρ σ s)
    (hm : Nat.beq σ.pc mark = false) : Go K P s :=
  .step (by rw [hs.pc]; intro e; rw [e, Nat.beq_refl] at hm; cases hm) h.1 h.2

/-- Other names for the cells from 128 on do not matter to a template. -/
theorem relit {ρ ρ' : Nat → Nat} {τ : SState} {t : MS} (h : SRel rom ρ τ t)
    (hl : (vLit τ.a && vLit τ.x && vLit τ.y && vLit τ.sp && vLit τ.c && vLit τ.z && vLit τ.d && vLit τ.n && vLit τ.v &&
      τ.cells.all (fun p => vLit p.2) && τ.facts.isEmpty) = true) (hρ : ∀ i, i < 128 → ρ i = ρ' i) : SRel rom ρ' τ t := by
  simp only [Bool.and_eq_true] at hl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, hc⟩, hf⟩ := hl
  have r := h.regs
  refine ⟨⟨vLit_rel h1 r.a, vLit_rel h2 r.x, vLit_rel h3 r.y, vLit_rel h4 r.sp, vLit_rel h5 r.c, vLit_rel h6 r.z, vLit_rel h7 r.d,
    vLit_rel h8 r.n, vLit_rel h9 r.v⟩, h.pc, fun i hi => ?_, ?_⟩
  · have hr := h.ram i hi
    have key : ∀ cs : Cells, cs.all (fun p => vLit p.2) = true → getCell cs i = some (.cell i) ∨ vLit (getCell cs i) = true := by
      intro cs
      induction cs with
      | nil => intro _; exact .inl rfl
      | cons p cs ih =>
        intro h
        simp only [List.all_cons, Bool.and_eq_true] at h
        obtain ⟨j, v⟩ := p
        simp only [getCell]
        cases Nat.beq i j with
        | true => exact .inr h.1
        | false => exact ih h.2
    rcases key _ hc with e | e
    · rw [e] at hr ⊢
      intro e' he; cases he
      have := hr _ rfl
      rw [E.ev] at this ⊢
      rw [← hρ i hi]; exact this
    · exact vLit_rel e hr
  · intro e n hm
    rw [List.isEmpty_iff.mp hf] at hm; cases hm

/-- The cells of `keep` except `l`. -/
def allBut (l : List Nat) : List Nat := keep.filter fun i => !memN l i

/-- What is known after a run: the target template, the conditions, the new cells, the old cells. -/
theorem path {K ram : Nat → Nat} {o τ : SState} {t : MS} (l : List Nat) (h : SRel rom (env K ram) o t)
    (hf : fits [] o τ = true) (ht : tidy o.cells = true) (hk : untouched (allBut l) o.cells = true) :
    SRel rom (env K t.ram) τ t ∧ Needs rom (env K ram) o.facts ∧ Sets rom (env K ram) t.ram o.cells ∧
      (∀ i, memN (allBut l) i = true → t.ram i = ram i) ∧
      ∀ i, Nat.blt i 128 = true → getCell o.cells i = some (.cell i) → t.ram i = ram i :=
  ⟨(fits_sound hf h).1, h.needs, h.sets ht, fun i hi => h.same hk i (memN_mem hi), fun i hi hc => by
    have hi := Nat.le_of_ble_eq_true hi
    have := h.ram i hi _ hc
    rw [E.ev, env_lt hi] at this
    exact this.symm⟩

theorem mem_cons_cases {α : Type} {P : α → Prop} {a : α} {l : List α} (h1 : P a) (h2 : ∀ x, x ∈ l → P x) : ∀ x, x ∈ a :: l → P x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h1
  · exact h2 x hx

end Barn.Code
