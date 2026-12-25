/-
  From files to the theorem.

  `Data` holds the bytes of the program, the snapshots and the packed buttons.  Nothing about the
  packing or the snapshots has to be trusted: whatever they are, `Data.forever` says that if all segments are
  accepted, some infinite input keeps this program in play for ever.  The run starts at power-on
  (`Machine.powerOn`), never at a snapshot.
-/
import NesLean.Segments
import Lean.Elab.Term
namespace NES

/-! ### Snapshots -/

/-- bytes of a snapshot: the state at the start of line 240, without the program -/
def snapSize : Nat := 35 + 2048 + 2048 + 32 + 256

/-- snapshot `i` of a file made by `tools/pack.cpp` -/
def snapAt (rom b : ByteArray) (rule : UInt8) (i : Nat) : Machine :=
  let o := i * snapSize
  let g (j : Nat) : UInt8 := b.get! (o + j)
  let w (j : Nat) : UInt16 := (g j).toUInt16 ||| ((g (j+1)).toUInt16 <<< 8)
  let x (j n : Nat) : ByteArray := b.extract (o + 35 + j) (o + 35 + j + n)
  { a := g 0, x := g 1, y := g 2, s := g 3, p := g 4, early := g 5, pc := w 25
    bus := {
      rom := rom, ram := x 0 2048, rule := rule, pos := (w 31).toUInt32 ||| ((w 33).toUInt32 <<< 16), par := g 6, nmi := g 9
      due := 1, vague := 0, fault := 0
      io := {
        vram := x 2048 2048, pal := x 4096 32, oam := x 4128 256, odd := g 7, vbl := g 8, ctrl := g 10, mask := g 11
        oamaddr := g 12, w := g 13, fineX := g 14, t := w 27, v := 0, vok := 0
        mctl := g 15, mchr0 := g 16, mchr1 := g 17, mprg := g 18, msh := g 19, mcnt := g 20
        strobe := g 21, sh1 := g 22, sh2 := g 23, pad := g 24 } } }

/-! ### Buttons

A packed file: 32 button bytes, then for each segment the position of its code (4 bytes, low first), then the
code.  A code byte is `5 bits: which button byte, 3 bits: n`.  It stands for n + 1 frames if n < 7, and for
8 + (the next byte) frames if n = 7. -/

def le4 (b : ByteArray) (o : Nat) : Nat :=
  (b.get! o).toNat + 256 * ((b.get! (o+1)).toNat + 256 * ((b.get! (o+2)).toNat + 256 * (b.get! (o+3)).toNat))

def rep : Nat → UInt8 → Array UInt8 → Array UInt8
  | 0, _, r => r
  | n + 1, v, r => rep n v (r.push v)

def unpack (b : ByteArray) (e : Nat) : (fuel o : Nat) → Array UInt8 → Array UInt8
  | 0, _, r => r
  | f + 1, o, r =>
    if o ≥ e then r
    else
      let c := b.get! o
      let v := b.get! (c >>> 3).toNat
      if c &&& 7 == 7 then unpack b e f (o + 2) (rep (8 + (b.get! (o+1)).toNat) v r)
      else unpack b e f (o + 1) (rep ((c &&& 7).toNat + 1) v r)

/-- segment `j` of a packed file -/
def segBytes (b : ByteArray) (j : Nat) : List UInt8 :=
  let o := le4 b (32 + 4 * j)
  let e := le4 b (36 + 4 * j)
  (unpack b e (e - o) o #[]).toList

/-! ### The check -/

structure Data where
  rom   : ByteArray
  /-- power-on: fill of the RAM, branch rule, picture position -/
  fill  : UInt8
  rule  : UInt8
  align : UInt8
  /-- power-on: parity of the sprite-copy cycles, blank flag -/
  par   : UInt8 := 0
  vbl   : UInt8 := 0
  snaps : ByteArray
  /-- number of segments of the prefix and of the loop -/
  a : Nat
  b : Nat
  /-- segments per file of buttons -/
  k : Nat
  file : Nat → ByteArray

namespace Data
variable (d : Data)

def start : Machine := Machine.powerOn d.rom ⟨Array.replicate 2048 d.fill⟩ d.rule d.align d.par d.vbl

/-- the state in which segment `i` starts; after the last one comes the start of the loop -/
def st (i : Nat) : Machine :=
  if i = 0 then d.start else if i ≥ d.a + d.b then snapAt d.rom d.snaps d.rule d.a else snapAt d.rom d.snaps d.rule i
def inp (i : Nat) : List UInt8 := segBytes (d.file (i / d.k)) (i % d.k)

/-- check segment `i` -/
def seg (i : Nat) : Bool :=
  let is := d.inp i
  !is.isEmpty && if i < d.a then segPre (d.st i) is (d.st (i + 1)) else segLoop (d.st i) is (d.st (i + 1)) (i == d.a)

/-- the indices of the segments of file `p` -/
def range (p : Nat) : List Nat := (List.range d.k).filterMap fun j => if p * d.k + j < d.a + d.b then some (p * d.k + j) else none

/-- check all segments of file `p`, each in a task of its own -/
def part (p : Nat) : Bool := ((d.range p).map fun i => Task.spawn fun _ => d.seg i).all Task.get

theorem part_sound {p i : Nat} (h : d.part p = true) (hk : 0 < d.k) (hi : i < d.a + d.b) (hp : i / d.k = p) : d.seg i = true := by
  unfold part at h
  rw [List.all_map, List.all_eq_true] at h
  refine h i ?_
  unfold range
  rw [List.mem_filterMap]
  have e : p * d.k + i % d.k = i := by rw [← hp, Nat.mul_comm]; exact Nat.div_add_mod i d.k
  exact ⟨i % d.k, List.mem_range.2 (Nat.mod_lt _ hk), by rw [e]; exact ite_eq_left hi⟩

/-- **The theorem that the files are plugged into.**  In words: there is an input for controller 1 (one byte of
buttons per picture, for ever) such that this program, on this machine, from power-on,
1. never does anything that the model leaves out;
2. from some moment on is always in play, and the curtain that ends a game is never falling;
3. completes rows again and again;
4. never gets stuck: every picture is reached. -/
theorem forever (ha : 0 < d.a) (hb : 0 < d.b) (hk : 0 < d.k) (n : Nat) (hn : d.a + d.b ≤ n * d.k)
    (h : ∀ p, p < n → d.part p = true) :
    ∃ u : Nat → UInt8, let c := nes.run u (d.start, 0)
      (∀ n, 0 < n → (c n).1.bus.fault = 0) ∧
      (∃ N, ∀ n, N ≤ n → (c n).1.bus.ram.get! 0xC0 = 4 ∧ (c n).1.bus.ram.get! 0x68 ≠ 10) ∧
      (∀ N, ∃ n, N ≤ n ∧ (c n).1.bus.ram.get! 0x56 ≠ 0) ∧
      (∀ F, ∃ n, F ≤ (c n).2) := by
  have all : ∀ i, i < d.a + d.b → d.seg i = true := fun i hi =>
    d.part_sound (h (i / d.k) (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega))) hk hi rfl
  have s0 : d.st 0 = d.start := ite_eq_left rfl
  rw [← s0]
  refine forever_of_segments d.inp d.st d.a d.b hb ?_ ?_ ?_ ?_
  · have := all d.a (by omega)
    unfold seg at this
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at this
    exact this.1
  · intro i hi
    have := all i (by omega)
    unfold seg at this
    simp only [Bool.and_eq_true, hi, ite_true] at this
    exact this.2
  · intro i l u
    have := all i u
    unfold seg at this
    simp only [Bool.and_eq_true, show ¬ i < d.a by omega, ite_false] at this
    exact this.2
  · unfold st
    rw [ite_eq_right (by omega), ite_eq_left (Nat.le_refl _), ite_eq_right (by omega), ite_eq_right (by omega)]
end Data

/-! ### Reading files while Lean elaborates (taken from the gb-lean project) -/

open Lean Elab Term
def hexDigit (c : UInt8) : UInt8 := if c ≥ 97 then c - 87 else c - 48
/-- decode a string of lower-case hex digits -/
def ofHex (s : String) : ByteArray := Id.run do
  let b := s.toUTF8
  let mut r := ByteArray.emptyWithCapacity (b.size / 2)
  for i in [0:b.size / 2] do
    r := r.push (hexDigit (b.get! (2 * i)) * 16 + hexDigit (b.get! (2 * i + 1)))
  return r
/-- `file_hex% "path"` is the contents of a file as a string of hex digits -/
elab "file_hex% " p:str : term => do
  let b ← IO.FS.readBinFile p.getString
  let d (n : UInt8) : UInt8 := if n < 10 then n + 48 else n + 87
  let r := b.foldl (fun (r : ByteArray) x => (r.push (d (x >>> 4))).push (d (x &&& 15))) (ByteArray.emptyWithCapacity (2 * b.size))
  return mkStrLit (String.fromUTF8! r)
end NES
