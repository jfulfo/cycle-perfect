/-
  Movie files (format: MOVIE_FORMAT.md), the checker, and the theorem that says
  what a successful check means.
-/
import GBLean.Machine
import GBLean.Replay
namespace GB
open Replay

/-- A condition on one byte of work RAM or high RAM. -/
structure Watch where
  adr   : UInt16
  /-- false: the byte must be in the set at every instruction boundary of the
  loop; true: it must be in the set at least once per lap -/
  reach : Bool
  /-- 256-bit set of byte values -/
  set   : ByteArray

structure Movie where
  watches : List Watch
  /-- joypad bytes before the loop, one per frame -/
  pre     : List UInt8
  /-- joypad bytes of the loop, one per frame -/
  loop    : List UInt8

/-! ### What the machine does under an infinite joypad stream -/

/-- The Game Boy as a clocked machine: instructions, "a joypad byte is due"
(every 17556 M-cycles), and taking that byte. -/
def gameBoy : Clocked Machine UInt8 where
  instr := Machine.step
  due   := Machine.due
  latch := Machine.latch

/-- The console from power-on under the joypad stream `u`: machine state and
number of joypad bytes taken, after `n` steps.  A step is one instruction, one
interrupt dispatch, one M-cycle of HALT, or the taking of a joypad byte. -/
def play (rom : ByteArray) (fill : UInt8) (u : Nat → UInt8) (n : Nat) : Machine × Nat :=
  gameBoy.run u (Machine.powerOn rom fill, 0) n

/-! ### Watches -/

/-- the byte of work RAM or high RAM at an address -/
def Machine.ram (m : Machine) (adr : UInt16) : UInt8 :=
  if adr ≥ 0xFF80 then m.bus.hram.get! (adr &&& 0x7F).toNat
  else m.bus.wram.get! (adr &&& 0x1FFF).toNat

def Watch.valid (w : Watch) : Bool :=
  w.set.size == 32 && ((w.adr ≥ 0xC000 && w.adr < 0xE000) || (w.adr ≥ 0xFF80 && w.adr < 0xFFFF))

def Watch.has (w : Watch) (v : UInt8) : Bool :=
  (w.set.get! (v >>> 3).toNat >>> (v &&& 7)) &&& 1 == 1

/-- the watched byte is in the watch's set -/
def Watch.holds (w : Watch) (m : Machine) : Bool := w.has (m.ram w.adr)

/-! ### The checker -/

/-- true in every state the checker accepts: nothing unmodelled has happened -/
def noFault (m : Machine) : Bool := m.bus.fault == 0

def okLoop (ws : List Watch) (m : Machine) : Bool :=
  noFault m && ws.all fun w => w.reach || w.holds m

/-- bit `i` is set if the `i`-th watch is a REACH watch that holds now -/
def hitMask : List Watch → Machine → Nat
  | [], _ => 0
  | w :: ws, m => 2 * hitMask ws m + (if w.reach && w.holds m then 1 else 0)

def allHit : List Watch → Nat → Bool
  | [], _ => true
  | w :: ws, h => (!w.reach || h.testBit 0) && allHit ws (h / 2)

/-- more steps than fit in a frame: every step takes at least one M-cycle -/
def frameFuel : Nat := 17600

/-- run the prefix -/
def runPre (rom : ByteArray) (fill : UInt8) (pre : List UInt8) : Option (Machine × Nat) :=
  gameBoy.frames noFault (fun _ => 0) frameFuel pre (Machine.powerOn rom fill) 0

/-- run the loop once -/
def runLoop (ws : List Watch) (loop : List UInt8) (S : Machine) : Option (Machine × Nat) :=
  gameBoy.frames (okLoop ws) (hitMask ws) frameFuel loop S 0

/-- **The checker.** -/
def check (rom : ByteArray) (fill : UInt8) (mv : Movie) : Bool :=
  !mv.loop.isEmpty && mv.watches.all Watch.valid &&
  match runPre rom fill mv.pre with
  | none => false
  | some (S, _) =>
    match runLoop mv.watches mv.loop S with
    | none => false
    | some (S', hits) => decide (S' = S) && allHit mv.watches hits

/-! ### Soundness -/

theorem hitMask_testBit (m : Machine) : ∀ (ws : List Watch) (i : Nat),
    (hitMask ws m).testBit i = true → ∃ h : i < ws.length, ws[i].holds m = true := by
  intro ws
  induction ws with
  | nil => intro i h; simp [hitMask] at h
  | cons w ws ih =>
    intro i h
    cases i with
    | zero =>
      refine ⟨by simp, ?_⟩
      simp only [hitMask, Nat.testBit_zero, decide_eq_true_eq] at h
      cases hc : (w.reach && w.holds m) with
      | true => simp only [Bool.and_eq_true] at hc; exact hc.2
      | false => rw [hc] at h; simp at h
    | succ i =>
      rw [Nat.testBit_succ] at h
      have hd : hitMask (w :: ws) m / 2 = hitMask ws m := by
        simp only [hitMask]; split <;> omega
      rw [hd] at h
      obtain ⟨h1, h2⟩ := ih i h
      exact ⟨by simp only [List.length_cons]; omega, by simpa using h2⟩

theorem allHit_testBit : ∀ (ws : List Watch) (h : Nat), allHit ws h = true →
    ∀ i, (hi : i < ws.length) → ws[i].reach = true → h.testBit i = true := by
  intro ws
  induction ws with
  | nil => intro h _ i hi; simp at hi
  | cons w ws ih =>
    intro h ha i hi hr
    simp only [allHit, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ha
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hr
      rcases ha.1 with h1 | h1
      · rw [hr] at h1; cases h1
      · exact h1
    | succ i =>
      rw [Nat.testBit_succ]
      simp only [List.getElem_cons_succ] at hr
      exact ih _ ha.2 i (by simpa using hi) hr

/-- What it means that the console, switched on with cartridge `rom` and given
the joypad stream `u`, plays for ever in the way the movie's watches describe. -/
structure PlaysForever (rom : ByteArray) (fill : UInt8) (mv : Movie) (u : Nat → UInt8) : Prop where
  /-- the joypad stream starts with the prefix ... -/
  starts : ∀ n, (h : n < mv.pre.length) → u n = mv.pre[n]
  /-- ... and is periodic from then on -/
  periodic : ∀ n, mv.pre.length ≤ n → u (n + mv.loop.length) = u n
  /-- nothing outside the model is ever touched -/
  modelled : ∀ n, (play rom fill u n).1.bus.fault = 0
  /-- after the prefix, every ALWAYS watch holds at every instruction boundary -/
  always : ∀ n, mv.pre.length < (play rom fill u n).2 →
    ∀ w ∈ mv.watches, w.reach = false → w.holds (play rom fill u n).1 = true
  /-- every REACH watch holds again and again -/
  reached : ∀ w ∈ mv.watches, w.reach = true →
    ∀ N, ∃ n, N ≤ n ∧ mv.pre.length < (play rom fill u n).2 ∧ w.holds (play rom fill u n).1 = true
  /-- time never stops: any number of frames is eventually played -/
  endless : ∀ F, ∃ n, F ≤ (play rom fill u n).2

/-- **Main theorem.**  If the checker accepts a movie for a ROM, then there is
an infinite joypad stream under which that ROM plays for ever. -/
theorem check_sound (rom : ByteArray) (fill : UInt8) (mv : Movie)
    (h : check rom fill mv = true) : ∃ u, PlaysForever rom fill mv u := by
  unfold check at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hne, _⟩, h⟩ := h
  have hne : mv.loop ≠ [] := by
    intro h0; rw [h0] at hne; simp at hne
  split at h
  case h_1 => cases h
  case h_2 S a hpre =>
  split at h
  case h_1 => cases h
  case h_2 S' hits hloop =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hS, hall⟩ := h
  subst hS
  obtain ⟨f1, f2, f3, f4⟩ := gameBoy.forever noFault (okLoop mv.watches) (hitMask mv.watches)
    frameFuel (Machine.powerOn rom fill) S' mv.pre mv.loop hne a hits hpre hloop
  refine ⟨script mv.pre mv.loop hne, ?_, ?_, ?_, ?_, ?_, f4⟩
  · intro n hn; exact script_pre hn
  · intro n hn; exact script_periodic _ _ _ n hn
  · intro n
    rcases Nat.lt_or_ge mv.pre.length (play rom fill (script mv.pre mv.loop hne) n).2 with hn | hn
    · have := f2 n hn
      simp only [okLoop, noFault, Bool.and_eq_true, beq_iff_eq] at this
      exact this.1
    · cases n with
      | zero => rfl
      | succ n =>
        have := f1 (n + 1) (Nat.succ_pos _) hn
        simp only [noFault, beq_iff_eq] at this
        exact this
  · intro n hn w hw hr
    have := f2 n hn
    simp only [okLoop, Bool.and_eq_true, List.all_eq_true] at this
    have := this.2 w hw
    simp only [hr, Bool.false_or] at this
    exact this
  · intro w hw hr N
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    obtain ⟨n, h1, h2, h3⟩ := f3 i (allHit_testBit _ _ hall i hi hr) N
    obtain ⟨_, h4⟩ := hitMask_testBit _ _ _ h3
    exact ⟨n, h1, h2, h4⟩

/-! ### Reading movie files -/

/-- 64-bit FNV-1a -/
def fnv1a (b : ByteArray) : UInt64 :=
  b.foldl (fun h x => (h ^^^ x.toUInt64) * 0x100000001b3) 0xcbf29ce484222325

def le (b : ByteArray) (i n : Nat) : Nat :=
  (List.range n).foldl (fun a k => a + (b.get! (i + k)).toNat * 256 ^ k) 0

/-- parse a GBFM version 1 file made for this ROM -/
def Movie.parse (rom b : ByteArray) : Except String Movie := do
  if b.size < 32 then throw "movie: too short"
  if le b 0 4 != 0x4D464247 then throw "movie: bad magic"
  if b.get! 4 != 1 || b.get! 5 != 0 || le b 24 8 != 0 then throw "movie: bad version or reserved bytes"
  let w := le b 6 2
  let p := le b 8 4
  let l := le b 12 4
  if b.size != 32 + 36 * w + p + l then throw "movie: wrong length"
  if l == 0 then throw "movie: empty loop"
  if rom.size != 32768 then throw "ROM: not 32768 bytes"
  if le b 16 8 != (fnv1a rom).toNat then throw "movie: made for a different ROM"
  let ws ← (List.range w).mapM fun i => do
    let o := 32 + 36 * i
    let kind := b.get! (o + 2)
    if kind > 1 || b.get! (o + 3) != 0 then throw s!"movie: bad watch {i}"
    let wt : Watch := ⟨(le b o 2).toUInt16, kind == 1, b.extract (o + 4) (o + 36)⟩
    if !wt.valid then throw s!"movie: watch {i} is outside work RAM and high RAM"
    return wt
  let o := 32 + 36 * w
  return ⟨ws, (b.extract o (o + p)).toList, (b.extract (o + p) (o + p + l)).toList⟩

end GB
