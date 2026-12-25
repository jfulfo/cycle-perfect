/-
  The replay in pieces that are checked at the same time.

  A snapshot is a machine state at a frame boundary, read from a file.  It is
  only a hint: the piece before it must END in exactly this state (all
  registers, all memories, all hardware counters: `decide (S' = S)`), and the
  piece after it STARTS there.  So the pieces join to one run from power-on,
  and `checkPar_sound` says that `check` accepts as well.  A wrong snapshot can
  only make the check fail.

  `Task.spawn f |>.get` is `f ()` by definition; tasks change the time, not the
  meaning.
-/
import GBLean.Fast
import GBLean.Tetris
namespace GB
open Replay

/-- The certified run from one frame boundary to another: the joypad bytes `is`
lead from `A` to `B`, and `ok` holds at every instruction boundary on the way. -/
def Leads (ok : Machine → Bool) (A : Machine) (is : List UInt8) (B : Machine) : Prop :=
  gameBoy.frames ok (fun _ => 0) frameFuel is A 0 = some (B, 0)

theorem frames_cons (ok : Machine → Bool) (mask : Machine → Nat) (fuel : Nat) (i : UInt8) (is : List UInt8)
    (A : Machine) (acc : Nat) : gameBoy.frames ok mask fuel (i :: is) A acc =
      if gameBoy.due A then
        (gameBoy.go ok mask fuel (gameBoy.latch A i) acc).bind fun r => gameBoy.frames ok mask fuel is r.1 r.2
      else none := by
  conv => lhs; unfold Clocked.frames
  split
  · cases gameBoy.go ok mask fuel (gameBoy.latch A i) acc <;> rfl
  · rfl

theorem frames_append (ok : Machine → Bool) (mask : Machine → Nat) (fuel : Nat) (is js : List UInt8) : ∀ A acc,
    gameBoy.frames ok mask fuel (is ++ js) A acc =
      (gameBoy.frames ok mask fuel is A acc).bind fun r => gameBoy.frames ok mask fuel js r.1 r.2 := by
  induction is with
  | nil => intro A acc; rfl
  | cons i is ih =>
    intro A acc
    rw [List.cons_append, frames_cons, frames_cons]
    split
    · cases gameBoy.go ok mask fuel (gameBoy.latch A i) acc with
      | none => rfl
      | some r => exact ih _ _
    · rfl

theorem Leads.append {ok : Machine → Bool} {A B C : Machine} {is js : List UInt8} (h : Leads ok A is B)
    (g : Leads ok B js C) : Leads ok A (is ++ js) C := by
  unfold Leads at *
  rw [frames_append, h]; exact g

/-- with a mask that is always 0 nothing is collected -/
theorem go_zero (ok : Machine → Bool) (k : Nat) : ∀ s r, gameBoy.go ok (fun _ => 0) k s 0 = some r → r.2 = 0 := by
  induction k with
  | zero => intro s r h; cases h
  | succ k ih =>
    intro s r h
    rw [go_succ] at h
    split at h
    · split at h
      · cases h; rfl
      · exact ih _ _ h
    · cases h
theorem frames_zero (ok : Machine → Bool) (fuel : Nat) (is : List UInt8) : ∀ s r,
    gameBoy.frames ok (fun _ => 0) fuel is s 0 = some r → r.2 = 0 := by
  induction is with
  | nil => intro s r h; cases h; rfl
  | cons i is ih =>
    intro s r h
    unfold Clocked.frames at h
    split at h
    · split at h
      · next hg => have := go_zero _ _ _ _ hg; dsimp only at this; subst this; exact ih _ _ h
      · cases h
    · cases h

/-- The same state with its own copy of the ROM.  Without it all tasks count
references to one object, and the cores fight over its cache line. -/
@[noinline] def own (m : Machine) : Machine :=
  { m with bus := { m.bus with rom := m.bus.rom.extract 0 m.bus.rom.size } }
theorem own_eq (m : Machine) : own m = m := by
  unfold own; rw [ByteArray.extract_zero_size]

/-- check one piece -/
@[specialize] def leads (ok : Machine → Bool) (A : Machine) (is : List UInt8) (B : Machine) : Bool :=
  match framesF ok (fun _ => 0) frameFuel is (own A) 0 with
  | some (S, _) => decide (S = B)
  | none => false

theorem leads_sound {ok : Machine → Bool} (hok : Blind ok) {A : Machine} {is : List UInt8} {B : Machine}
    (h : leads ok A is B = true) : Leads ok A is B := by
  unfold leads at h
  rw [own_eq, framesF_eq _ _ hok (blind_const 0)] at h
  split at h
  · next S a hs =>
    have := frames_zero _ _ _ _ _ hs
    dsimp only at this
    rw [Leads, hs, this, of_decide_eq_true h]
  · cases h

/-- the last piece: the rest of the prefix, then the loop, back to the same state -/
def closes (A : Machine) (is : List UInt8) (ws : List Watch) (loop : List UInt8) : Bool :=
  match framesF noFault (fun _ => 0) frameFuel is (own A) 0 with
  | some (S, _) =>
    match runLoopF ws loop S with
    | none => false
    | some (S', hits) => decide (S' = S) && allHit ws hits
  | none => false

/-- The pieces: `n` frames lead to the snapshot `B`, and so on; what is left of
the prefix goes with the loop. -/
def pieces (ws : List Watch) (loop : List UInt8) : List (Nat × Machine) → Machine → List UInt8 → List (Unit → Bool)
  | [], A, is => [fun _ => closes A is ws loop]
  | (n, B) :: r, A, is =>
    let a := is.take n
    (fun _ => leads noFault A a B) :: pieces ws loop r B (is.drop n)

/-- evaluate all, each in a task of its own -/
def allPar (l : List (Unit → Bool)) : Bool := (l.map fun f => Task.spawn f).all Task.get

theorem allPar_eq (l : List (Unit → Bool)) : allPar l = l.all fun f => f () := by
  unfold allPar; rw [List.all_map]; rfl

/-- **The checker, in pieces.** -/
def checkPar (rom : ByteArray) (fill : UInt8) (mv : Movie) (snaps : List (Nat × Machine)) : Bool :=
  !mv.loop.isEmpty && mv.watches.all Watch.valid &&
    allPar (pieces mv.watches mv.loop snaps (Machine.powerOn rom fill) mv.pre)

theorem pieces_sound (ws : List Watch) (loop : List UInt8) : ∀ snaps A is,
    (pieces ws loop snaps A is).all (fun f => f ()) = true →
    ∃ S hits, Leads noFault A is S ∧ runLoop ws loop S = some (S, hits) ∧ allHit ws hits = true := by
  intro snaps
  induction snaps with
  | nil =>
    intro A is h
    simp only [pieces, List.all_cons, List.all_nil, Bool.and_true] at h
    unfold closes at h
    rw [own_eq, framesF_eq _ _ blind_noFault (blind_const 0)] at h
    split at h
    · next S a hs =>
      rw [runLoopF_eq] at h
      split at h
      · cases h
      · next S' hits hl =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨h1, h2⟩ := h
        subst h1
        have := frames_zero _ _ _ _ _ hs
        dsimp only at this; subst this
        exact ⟨S', hits, hs, hl, h2⟩
    · cases h
  | cons p r ih =>
    intro A is h
    simp only [pieces, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨S, hits, h1, h2, h3⟩ := ih _ _ h.2
    refine ⟨S, hits, ?_, h2, h3⟩
    have := (leads_sound blind_noFault h.1).append h1
    rwa [List.take_append_drop] at this

/-- If the pieces are accepted, `check` accepts, whatever the snapshots are. -/
theorem checkPar_sound {rom : ByteArray} {fill : UInt8} {mv : Movie} {snaps : List (Nat × Machine)}
    (h : checkPar rom fill mv snaps = true) : check rom fill mv = true := by
  unfold checkPar at h
  rw [allPar_eq] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨S, hits, g1, g2, g3⟩ := pieces_sound _ _ _ _ _ h3
  unfold check runPre
  rw [show gameBoy.frames noFault (fun _ => 0) frameFuel mv.pre (Machine.powerOn rom fill) 0 = some (S, 0) from g1]
  simp only [h1, h2, g2, g3, decide_true, Bool.and_true]

/-- `checkTetris`, faster, in one piece -/
def checkTetrisF (rom : ByteArray) (fill : UInt8) (mv : Movie) : Bool :=
  sha1 rom == tetrisSha1 && checkF rom fill { mv with watches := tetrisGoal ++ mv.watches }
@[csimp] theorem checkTetris_eq_checkTetrisF : @checkTetris = @checkTetrisF := by
  funext rom fill mv
  unfold checkTetris checkTetrisF
  rw [check_eq_checkF]

/-- `checkTetris`, in pieces -/
def checkTetrisPar (rom : ByteArray) (fill : UInt8) (mv : Movie) (snaps : List (Nat × Machine)) : Bool :=
  sha1 rom == tetrisSha1 && checkPar rom fill { mv with watches := tetrisGoal ++ mv.watches } snaps

theorem checkTetrisPar_sound {rom : ByteArray} {fill : UInt8} {mv : Movie} {snaps : List (Nat × Machine)}
    (h : checkTetrisPar rom fill mv snaps = true) : checkTetris rom fill mv = true := by
  simp only [checkTetrisPar, Bool.and_eq_true] at h
  simp only [checkTetris, Bool.and_eq_true]
  exact ⟨h.1, checkPar_sound h.2⟩

/-! ### Snapshot files

Nothing below matters to soundness.  A snapshot is the state without the ROM. -/

def putLE (b : ByteArray) (v n : Nat) : ByteArray :=
  (List.range n).foldl (fun b k => b.push (v / 256 ^ k).toUInt8) b

def Machine.toBytes (m : Machine) : ByteArray :=
  let s := m.bus
  let b := ByteArray.mk #[m.a, m.f, m.b, m.c, m.d, m.e, m.h, m.l, m.ime, m.halt, s.joy, s.p1, s.sb, s.sc, s.serN, s.tima,
    s.tma, s.tac, s.timSt, s.ifl, s.ier, s.lcdc, s.stat, s.scy, s.scx, s.lyc, s.bgp, s.obp0, s.obp1, s.wy, s.wx, s.line,
    s.cyc, s.m3i, s.m3late.toUInt8, s.m3v, s.m3u.toUInt8, s.first.toUInt8, s.statLine.toUInt8, s.lyEq.toUInt8, s.dma,
    s.dmaPend, s.dmaSrc, s.dmaPos]
  let b := putLE (putLE (putLE b m.sp.toNat 2) m.pc.toNat 2) s.div.toNat 2
  let b := putLE (putLE (putLE b s.undefN.toNat 4) s.fault.toNat 4) s.clk.toNat 4
  b ++ s.vram ++ s.wram ++ s.oam ++ s.hram ++ s.undef

/-- bytes of one snapshot -/
def snapSize : Nat := 62 + 0x2000 + 0x2000 + 0xA0 + 0x80 + 0x2120

def Machine.ofBytes (rom b : ByteArray) (o : Nat) : Machine :=
  let g (i : Nat) : UInt8 := b.get! (o + i)
  let t (i : Nat) : Bool := g i != 0
  let w (i : Nat) : Nat := le b (o + i) 4
  let h (i : Nat) : Nat := le b (o + i) 2
  let x (i n : Nat) : ByteArray := b.extract (o + 62 + i) (o + 62 + i + n)
  { a := g 0, f := g 1, b := g 2, c := g 3, d := g 4, e := g 5, h := g 6, l := g 7, ime := g 8, halt := g 9
    sp := (h 44).toUInt16, pc := (h 46).toUInt16
    bus := {
      rom := rom, vram := x 0 0x2000, wram := x 0x2000 0x2000, oam := x 0x4000 0xA0, hram := x 0x40A0 0x80
      undef := x 0x4120 0x2120
      undefN := (w 50).toUInt32, fault := (w 54).toUInt32, clk := (w 58).toUInt32, div := (h 48).toUInt16
      joy := g 10, p1 := g 11, sb := g 12, sc := g 13, serN := g 14, tima := g 15, tma := g 16, tac := g 17, timSt := g 18
      ifl := g 19, ier := g 20, lcdc := g 21, stat := g 22, scy := g 23, scx := g 24, lyc := g 25, bgp := g 26
      obp0 := g 27, obp1 := g 28, wy := g 29, wx := g 30, line := g 31, cyc := g 32, m3i := g 33, m3late := t 34
      m3v := g 35, m3u := t 36, first := t 37, statLine := t 38, lyEq := t 39, dma := g 40, dmaPend := g 41
      dmaSrc := g 42, dmaPos := g 43 } }

/-- A snapshot file: for each snapshot the number of frames since the one before
(4 bytes) and the state. -/
def snapsOf (rom b : ByteArray) : List (Nat × Machine) :=
  (List.range (b.size / (4 + snapSize))).map fun i =>
    let o := i * (4 + snapSize)
    (le b o 4, Machine.ofBytes rom b (o + 4))

/-- make the snapshots: one after every `n` frames of the prefix -/
partial def makeSnaps (rom : ByteArray) (fill : UInt8) (pre : List UInt8) (n : Nat) : Option ByteArray :=
  let rec go (m : Machine) (is : List UInt8) (left : Nat) (acc : ByteArray) : Option ByteArray :=
    if left ≤ n || n == 0 then some acc
    else match framesF noFault (fun _ => 0) frameFuel (is.take n) m 0 with
      | some (m, _) => go m (is.drop n) (left - n) (putLE acc n 4 ++ m.toBytes)
      | none => none
  go (Machine.powerOn rom fill) pre pre.length ByteArray.empty

end GB
