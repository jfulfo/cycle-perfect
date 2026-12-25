/-
  A faster way to compute the replay, proved equal to the definition.

  `Machine.step` rebuilds the records of the CPU and of the hardware in every CPU cycle.  Most of the
  time that is not needed: until the next event of the picture unit nothing happens but
  `pos + 3` and `par ^^^ 1`, and most instructions touch only RAM and ROM.  `run` executes whole
  instructions as long as that is so, with the registers, the picture position and the parity as plain
  arguments of a loop, so no record is built.  It stops (and `Machine.step` takes over) before an
  instruction that touches anything else, near an event, and at the wait loop.

  Nothing here is trusted: `framesQ_eq` says that the result is the one of `Clocked.frames nes`.
-/
import NesLean.Fast
namespace NES
open Replay
namespace Flat

/-- the hardware when nothing is pending -/
@[inline] def qs (rom ram : ByteArray) (io : Io) (rule : UInt8) (pos : UInt32) (par : UInt8) : Sys :=
  { rom, ram, io, pos, par, nmi := 0, rule, due := 0, vague := 0, fault := 0 }

/-- no event in the next `d` dots -/
def Calm (pos : UInt32) (d : Nat) : Prop :=
  pos.toNat + d < 81842 ∨ (81842 ≤ pos.toNat ∧ pos.toNat + d < 82184) ∨
  (82184 ≤ pos.toNat ∧ pos.toNat + d < 89004) ∨ (89004 ≤ pos.toNat ∧ pos.toNat + d < 89342)

theorem Calm.next {pos : UInt32} {d : Nat} (h : Calm pos (d + 3)) : Calm (pos + 3) d := by
  unfold Calm at *
  have : (pos + 3).toNat = pos.toNat + 3 := by rw [UInt32.toNat_add]; show (_ + 3) % 4294967296 = _; omega
  omega
theorem Calm.le {pos : UInt32} {d e : Nat} (h : Calm pos d) (l : e ≤ d) : Calm pos e := by unfold Calm at *; omega

theorem tick_q (rom ram : ByteArray) (io : Io) (rule : UInt8) (pos : UInt32) (par : UInt8) (h : Calm pos 3) :
    Sys.tick (qs rom ram io rule pos par) = qs rom ram io rule (pos + 3) (par ^^^ 1) := by
  have t : (pos + 3).toNat = pos.toNat + 3 := by
    unfold Calm at h; rw [UInt32.toNat_add]; show (_ + 3) % 4294967296 = _; omega
  unfold Sys.tick qs
  dsimp only
  simp only [beq_self_eq_true, ite_true]
  by_cases h0 : pos + 3 < Sys.posDue
  · rw [ite_eq_left h0]
  · rw [ite_eq_right h0]
    unfold Sys.event
    have lt : ∀ q : UInt32, (pos + 3 < q) = (pos.toNat + 3 < q.toNat) := fun q => by rw [UInt32.lt_iff_toNat_lt, t]
    simp only [lt] at h0 ⊢
    unfold Calm at h
    change ¬ pos.toNat + 3 < 81842 at h0
    rw [ite_eq_right (show ¬ pos.toNat + 3 < (Sys.posDue + 3).toNat by show ¬ _ < 81845; omega)]
    by_cases h1 : pos.toNat + 3 < 82184
    · exact ite_eq_left h1
    · rw [ite_eq_right (show ¬ pos.toNat + 3 < Sys.posSet.toNat from h1), ite_eq_right (show ¬ pos.toNat + 3 < (Sys.posSet + 3).toNat by show ¬ _ < 82187; omega)]
      by_cases h2 : pos.toNat + 3 < 89004
      · exact ite_eq_left h2
      · rw [ite_eq_right (show ¬ pos.toNat + 3 < Sys.posClr.toNat from h2), ite_eq_right (show ¬ pos.toNat + 3 < (Sys.posClr + 3).toNat by show ¬ _ < 89007; omega)]
        exact ite_eq_left (show pos.toNat + 3 < 89342 by omega)

/-! ### Memory -/

@[inline] def isMem (a : UInt16) : Bool := a < 0x2000 || a ≥ 0x8000
/-- a read here whose value is not used does nothing -/
@[inline] def idleOk (a : UInt16) : Bool := a < 0x2000 || a ≥ 0x8000 || (0x4000 ≤ a && a ≤ 0x4014)
@[inline] def code (rom : ByteArray) (a : UInt16) : UInt8 := Sys.byteAt rom (a &&& 0x7FFF)
@[inline] def low (ram : ByteArray) (a : UInt16) : UInt8 := Sys.byteAt ram (a &&& 0x7FF)
@[inline] def mem (rom ram : ByteArray) (a : UInt16) : UInt8 := if a < 0x2000 then low ram a else code rom a

theorem mem_code (rom ram : ByteArray) (a : UInt16) (h : a ≥ 0x8000) : mem rom ram a = code rom a := by
  unfold mem; apply ite_eq_right
  intro h'; have h1 := UInt16.lt_iff_toNat_lt.1 h'; have h2 := UInt16.le_iff_toNat_le.1 h
  change a.toNat < 8192 at h1; change 32768 ≤ a.toNat at h2; omega
theorem isMem_rom (a : UInt16) (h : a ≥ 0x8000) : isMem a = true := by
  unfold isMem; rw [decide_eq_true h, Bool.or_true]
theorem idleOk_mem (a : UInt16) (h : isMem a = true) : idleOk a = true := by
  unfold isMem at h; unfold idleOk; rw [h]; rfl

section Bus
variable (rom ram : ByteArray) (io : Io) (rule : UInt8) (pos : UInt32) (par : UInt8) (a x y s p e : UInt8) (pc : UInt16)

theorem peek_q (ad : UInt16) (h : isMem ad = true) : Sys.peek (qs rom ram io rule pos par) ad = mem rom ram ad := by
  unfold Sys.peek mem
  by_cases h1 : ad < 0x2000
  · simp only [h1, ite_true]; rfl
  · have h2 : ad ≥ 0x8000 := by simpa [isMem, h1] using h
    simp only [h1, h2, ite_true, ite_false]; rfl

theorem readFx_q (ad : UInt16) (h : isMem ad = true) : Sys.readFx (qs rom ram io rule pos par) ad = qs rom ram io rule pos par :=
  (readFx_mem _ ad (by simpa [isMem] using h)).1

theorem idleFx_q (ad : UInt16) (h : idleOk ad = true) : Sys.idleFx (qs rom ram io rule pos par) ad = qs rom ram io rule pos par := by
  unfold idleOk at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact (readFx_mem _ ad h).2
  · unfold Sys.idleFx; rw [ite_eq_left h]; split
    · rfl
    · split <;> rfl

theorem read_q (ad : UInt16) (h : isMem ad = true) (c : Calm pos 3) :
    Core.read (⟨a, x, y, s, p, e, pc, qs rom ram io rule pos par⟩ : Machine) ad =
      (mem rom ram ad, ⟨a, x, y, s, p, e, pc, qs rom ram io rule (pos + 3) (par ^^^ 1)⟩) := by
  unfold Core.read
  show (Sys.peek (Sys.tick (qs rom ram io rule pos par)) ad, (⟨a, x, y, s, p, e, pc, Sys.readFx (Sys.tick (qs rom ram io rule pos par)) ad⟩ : Machine)) = _
  rw [tick_q _ _ _ _ _ _ c, peek_q _ _ _ _ _ _ _ h, readFx_q _ _ _ _ _ _ _ h]
theorem idle_q (ad : UInt16) (h : idleOk ad = true) (c : Calm pos 3) :
    Core.idle (⟨a, x, y, s, p, e, pc, qs rom ram io rule pos par⟩ : Machine) ad =
      ⟨a, x, y, s, p, e, pc, qs rom ram io rule (pos + 3) (par ^^^ 1)⟩ := by
  show (⟨a, x, y, s, p, e, pc, Sys.idleFx (Sys.tick (qs rom ram io rule pos par)) ad⟩ : Machine) = _
  rw [tick_q _ _ _ _ _ _ c, idleFx_q _ _ _ _ _ _ _ h]

/-- a write to a sound register, which changes nothing in the model -/
@[inline] def isSound (ad : UInt16) (d : UInt8) : Bool := (0x4000 ≤ ad && ad < 0x4014) || (ad == 0x4015 && d &&& 0x10 == 0) || ad == 0x4017

theorem write_q (ad : UInt16) (d : UInt8) (h : ad < 0x2000) (c : Calm pos 3) :
    Core.write (⟨a, x, y, s, p, e, pc, qs rom ram io rule pos par⟩ : Machine) ad d =
      ⟨a, x, y, s, p, e, pc, qs rom (Sys.put ram (ad &&& 0x7FF) d) io rule (pos + 3) (par ^^^ 1)⟩ := by
  show (⟨a, x, y, s, p, e, pc, Sys.poke (Sys.tick (qs rom ram io rule pos par)) ad d⟩ : Machine) = _
  rw [tick_q _ _ _ _ _ _ c]; unfold Sys.poke; rw [ite_eq_left h]; rfl
theorem write2_q (ad : UInt16) (d : UInt8) (h : ad < 0x2000) (c : Calm pos 3) :
    Core.write2 (⟨a, x, y, s, p, e, pc, qs rom ram io rule pos par⟩ : Machine) ad d =
      ⟨a, x, y, s, p, e, pc, qs rom (Sys.put ram (ad &&& 0x7FF) d) io rule (pos + 3) (par ^^^ 1)⟩ := by
  show (⟨a, x, y, s, p, e, pc, Sys.poke2 (Sys.tick (qs rom ram io rule pos par)) ad d⟩ : Machine) = _
  have h' : ¬ ad ≥ 0x8000 := by
    intro h'; have h1 := UInt16.lt_iff_toNat_lt.1 h; have h2 := UInt16.le_iff_toNat_le.1 h'
    change ad.toNat < 8192 at h1; change 32768 ≤ ad.toNat at h2; omega
  rw [tick_q _ _ _ _ _ _ c]; unfold Sys.poke2 Sys.poke; rw [ite_eq_right h', ite_eq_left h]; rfl
theorem write_sound (ad : UInt16) (d : UInt8) (h : isSound ad d = true) (c : Calm pos 3) :
    Core.write (⟨a, x, y, s, p, e, pc, qs rom ram io rule pos par⟩ : Machine) ad d =
      ⟨a, x, y, s, p, e, pc, qs rom ram io rule (pos + 3) (par ^^^ 1)⟩ := by
  show (⟨a, x, y, s, p, e, pc, Sys.poke (Sys.tick (qs rom ram io rule pos par)) ad d⟩ : Machine) = _
  rw [tick_q _ _ _ _ _ _ c]
  congr 1
  unfold isSound at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with (h | h) | h
  · have h1 : 16384 ≤ ad.toNat := UInt16.le_iff_toNat_le.1 h.1
    have h2 : ad.toNat < 16404 := UInt16.lt_iff_toNat_lt.1 h.2
    unfold Sys.poke Sys.ioWrite
    rw [ite_eq_right (by rw [UInt16.lt_iff_toNat_lt]; show ¬ _ < 8192; omega),
      ite_eq_right (by show ¬ (0x8000 : UInt16) ≤ ad; rw [UInt16.le_iff_toNat_le]; show ¬ 32768 ≤ _; omega),
      ite_eq_right (by rw [UInt16.lt_iff_toNat_lt]; show ¬ _ < 16384; omega), ite_eq_left h.2]
  · obtain ⟨h1, h2⟩ := h
    subst h1
    show (if (d &&& 0x10 != 0) = true then _ else _) = _
    rw [show (d &&& 0x10 != 0) = false by simp [h2]]; rfl
  · subst h; rfl
end Bus

/-! ### Instructions, as functions of plain values

`k` receives the results.  `kw` is called instead if RAM may have changed, `stop` if the instruction is
to be left to `Machine.step`. -/

/-- the effective address: address, PC, dots, parity.  See `Core.ea`. -/
@[inline] def eaF {α : Type} (rom ram : ByteArray) (x y : UInt8) (pc : UInt16) (m : Mode) (w : Bool)
    (k : UInt16 → UInt16 → UInt32 → UInt8 → α) (stop : Unit → α) : α :=
  match m with
  | .imm => k pc (pc + 1) 0 0
  | .zp  => k (code rom pc).toUInt16 (pc + 1) 3 1
  | .zpx => k (code rom pc + x).toUInt16 (pc + 1) 6 0
  | .zpy => k (code rom pc + y).toUInt16 (pc + 1) 6 0
  | .abs => k (Core.mk16 (code rom (pc + 1)) (code rom pc)) (pc + 2) 6 0
  | .abx =>
    let l := code rom pc
    let h := code rom (pc + 1)
    let e := Core.mk16 h l + x.toUInt16
    let q := Core.mk16 h (l + x)
    if w || q != e then (if idleOk q then k e (pc + 2) 9 1 else stop ()) else k e (pc + 2) 6 0
  | .aby =>
    let l := code rom pc
    let h := code rom (pc + 1)
    let e := Core.mk16 h l + y.toUInt16
    let q := Core.mk16 h (l + y)
    if w || q != e then (if idleOk q then k e (pc + 2) 9 1 else stop ()) else k e (pc + 2) 6 0
  | .inx =>
    let z := code rom pc + x
    k (Core.mk16 (low ram (z + 1).toUInt16) (low ram z.toUInt16)) (pc + 1) 12 0
  | .iny =>
    let z := code rom pc
    let l := low ram z.toUInt16
    let h := low ram (z + 1).toUInt16
    let e := Core.mk16 h l + y.toUInt16
    let q := Core.mk16 h (l + y)
    if w || q != e then (if idleOk q then k e (pc + 1) 12 0 else stop ()) else k e (pc + 1) 9 1

@[inline] def rdF {α : Type} (o : RdOp) (a x y p v : UInt8) (k : UInt8 → UInt8 → UInt8 → UInt8 → α) : α :=
  match o with
  | .ora => let r := a ||| v; k r x y (Core.nz p r)
  | .and => let r := a &&& v; k r x y (Core.nz p r)
  | .eor => let r := a ^^^ v; k r x y (Core.nz p r)
  | .adc =>
    let r : UInt16 := a.toUInt16 + v.toUInt16 + (p &&& (1 : UInt8)).toUInt16
    let b := r.toUInt8
    let o : UInt8 := ((a ^^^ b) &&& (v ^^^ b) &&& (0x80 : UInt8)) >>> 1
    let c : UInt8 := (r >>> 8).toUInt8
    let q : UInt8 := p &&& 0xBE
    k b x y (Core.nz (q ||| o ||| c) b)
  | .sbc =>
    let v := ~~~v
    let r : UInt16 := a.toUInt16 + v.toUInt16 + (p &&& (1 : UInt8)).toUInt16
    let b := r.toUInt8
    let o : UInt8 := ((a ^^^ b) &&& (v ^^^ b) &&& (0x80 : UInt8)) >>> 1
    let c : UInt8 := (r >>> 8).toUInt8
    let q : UInt8 := p &&& 0xBE
    k b x y (Core.nz (q ||| o ||| c) b)
  | .cmp => k a x y (Core.nz (Core.withC p (a ≥ v)) (a - v))
  | .cpx => k a x y (Core.nz (Core.withC p (x ≥ v)) (x - v))
  | .cpy => k a x y (Core.nz (Core.withC p (y ≥ v)) (y - v))
  | .lda => k v x y (Core.nz p v)
  | .ldx => k a v y (Core.nz p v)
  | .ldy => k a x v (Core.nz p v)
  | .bit => k a x y ((p &&& 0x3D) ||| (v &&& 0xC0) ||| (if v &&& a == 0 then 2 else 0))

@[inline] def stF (o : StOp) (a x y : UInt8) : UInt8 := match o with | .a => a | .x => x | .y => y

@[inline] def mwF {α : Type} (o : MwOp) (p v : UInt8) (k : UInt8 → UInt8 → α) : α :=
  match o with
  | .asl => let r := v <<< 1; k r (Core.nz (Core.withC p (v &&& 0x80 != 0)) r)
  | .rol => let r := (v <<< 1) ||| (p &&& 1); k r (Core.nz (Core.withC p (v &&& 0x80 != 0)) r)
  | .lsr => let r := v >>> 1; k r (Core.nz (Core.withC p (v &&& 1 != 0)) r)
  | .ror => let r := (v >>> 1) ||| ((p &&& 1) <<< 7); k r (Core.nz (Core.withC p (v &&& 1 != 0)) r)
  | .inc => let r := v + 1; k r (Core.nz p r)
  | .dec => let r := v - 1; k r (Core.nz p r)

@[inline] def imF {α : Type} (o : ImOp) (a x y s p : UInt8) (k : UInt8 → UInt8 → UInt8 → UInt8 → UInt8 → α) : α :=
  match o with
  | .tax => k a a y s (Core.nz p a)
  | .tay => k a x a s (Core.nz p a)
  | .txa => k x x y s (Core.nz p x)
  | .tya => k y x y s (Core.nz p y)
  | .tsx => k a s y s (Core.nz p s)
  | .txs => k a x y x p
  | .inx => let r := x + 1; k a r y s (Core.nz p r)
  | .iny => let r := y + 1; k a x r s (Core.nz p r)
  | .dex => let r := x - 1; k a r y s (Core.nz p r)
  | .dey => let r := y - 1; k a x r s (Core.nz p r)
  | .clc => k a x y s (p &&& 0xFE)
  | .sec => k a x y s (p ||| 0x01)
  | .cli => k a x y s (p &&& 0xFB)
  | .sei => k a x y s (p ||| 0x04)
  | .clv => k a x y s (p &&& 0xBF)
  | .cld => k a x y s (p &&& 0xF7)
  | .sed => k a x y s (p ||| 0x08)
  | .nop => k a x y s p

@[inline] def stk (s : UInt8) : UInt16 := 0x100 ||| s.toUInt16

/-- one instruction; the arguments of `k` and `kw`: RAM, A, X, Y, S, P, `early`, PC, dots, cycles mod 2 -/
@[inline] def oneF {α : Type} (rom ram : ByteArray) (a x y s p : UInt8) (pc : UInt16)
    (k kw : ByteArray → UInt8 → UInt8 → UInt8 → UInt8 → UInt8 → UInt8 → UInt16 → UInt32 → UInt8 → α) (stop : Unit → α) : α :=
  match decode (code rom pc) with
  | .rd o m => eaF rom ram x y (pc + 1) m false (fun ad pc n q =>
      if isMem ad then rdF o a x y p (mem rom ram ad) fun a x y p => k ram a x y s p 0 pc (n + 6) q else stop ()) stop
  | .st o m => eaF rom ram x y (pc + 1) m true (fun ad pc n q =>
      let v := stF o a x y
      if ad < 0x2000 then kw (Sys.put ram (ad &&& 0x7FF) v) a x y s p 0 pc (n + 6) q
      else if isSound ad v then k ram a x y s p 0 pc (n + 6) q else stop ()) stop
  | .mw o m => eaF rom ram x y (pc + 1) m true (fun ad pc n q =>
      if ad < 0x2000 then
        let v := low ram ad
        mwF o p v fun r p => kw (Sys.put (Sys.put ram (ad &&& 0x7FF) v) (ad &&& 0x7FF) r) a x y s p 0 pc (n + 12) q
      else stop ()) stop
  | .ac o => mwF o p a fun r p => k ram r x y s p 0 (pc + 1) 6 0
  | .im o => imF o a x y s p fun a x y s p => k ram a x y s p 0 (pc + 1) 6 0
  | .br mask want =>
    let q := pc + 2
    if p &&& mask == want then
      let n := q + Core.sext (code rom (pc + 1))
      if (n ^^^ q) &&& 0xFF00 != 0 then
        if idleOk ((q &&& 0xFF00) ||| (n &&& 0xFF)) then k ram a x y s p 0 n 12 0 else stop ()
      else k ram a x y s p 1 n 9 1
    else k ram a x y s p 0 q 6 0
  | .jmp => k ram a x y s p 0 (Core.mk16 (code rom (pc + 2)) (code rom (pc + 1))) 9 1
  | .jmpi =>
    let q := Core.mk16 (code rom (pc + 2)) (code rom (pc + 1))
    let r := (q &&& 0xFF00) ||| ((q + 1) &&& 0xFF)
    if isMem q && isMem r then k ram a x y s p 0 (Core.mk16 (mem rom ram r) (mem rom ram q)) 15 1 else stop ()
  | .jsr =>
    let q := pc + 2
    kw (Sys.put (Sys.put ram (stk s &&& 0x7FF) (Core.hi q)) (stk (s - 1) &&& 0x7FF) (Core.lo q)) a x y (s - 1 - 1) p 0
      (Core.mk16 (code rom q) (code rom (pc + 1))) 18 0
  | .rts =>
    let q := Core.mk16 (low ram (stk (s + 1 + 1))) (low ram (stk (s + 1)))
    if idleOk q then k ram a x y (s + 1 + 1) p 0 (q + 1) 18 0 else stop ()
  | .pha => kw (Sys.put ram (stk s &&& 0x7FF) a) a x y (s - 1) p 0 (pc + 1) 9 1
  | .php => kw (Sys.put ram (stk s &&& 0x7FF) (p ||| 0x30)) a x y (s - 1) p 0 (pc + 1) 9 1
  | .pla => let v := low ram (stk (s + 1)); k ram v x y (s + 1) (Core.nz p v) 0 (pc + 1) 12 0
  | .plp => k ram a x y (s + 1) (Core.unpackP (low ram (stk (s + 1)))) 0 (pc + 1) 12 0
  | _ => stop ()

/-! ### Each is what `Core.step` does -/

theorem zp_lt (z : UInt8) : z.toUInt16 < 0x2000 := by
  rw [UInt16.lt_iff_toNat_lt]; show z.toNat < 8192; have := z.toNat_lt; omega
theorem lt_mem {ad : UInt16} (h : ad < 0x2000) : isMem ad = true := by unfold isMem; rw [decide_eq_true h]; rfl
theorem zp_mem (z : UInt8) : isMem z.toUInt16 = true := lt_mem (zp_lt z)
theorem stk_lt (s : UInt8) : stk s < 0x2000 := by
  rw [UInt16.lt_iff_toNat_lt]; unfold stk; rw [UInt16.toNat_or]
  show (256 ||| s.toNat) < 2 ^ 13
  exact Nat.or_lt_two_pow (by decide) (by have := s.toNat_lt; omega)
theorem stk_mem (s : UInt8) : isMem (stk s) = true := lt_mem (stk_lt s)
theorem mem_low (rom ram : ByteArray) (ad : UInt16) (h : ad < 0x2000) : mem rom ram ad = low ram ad := ite_eq_left h
theorem mem_zp (rom ram : ByteArray) (z : UInt8) : mem rom ram z.toUInt16 = low ram z.toUInt16 := mem_low _ _ _ (zp_lt z)
theorem mem_stk (rom ram : ByteArray) (z : UInt8) : mem rom ram (stk z) = low ram (stk z) := mem_low _ _ _ (stk_lt z)
theorem zp_idle (z : UInt8) : idleOk z.toUInt16 = true := idleOk_mem _ (zp_mem z)
theorem stk_idle (z : UInt8) : idleOk (stk z) = true := idleOk_mem _ (stk_mem z)
theorem u11 : (1 ^^^ 1 : UInt8) = 0 := by decide

/-- the program counter stays in ROM for this instruction -/
def Pc (pc : UInt16) : Prop := 32768 ≤ pc.toNat ∧ pc.toNat ≤ 65532
theorem Pc.at {pc : UInt16} (h : Pc pc) (k : UInt16) (hk : k.toNat ≤ 3) : pc + k ≥ 0x8000 := by
  unfold Pc at h
  show (0x8000 : UInt16) ≤ _
  rw [UInt16.le_iff_toNat_le, UInt16.toNat_add]; show 32768 ≤ _; omega

section Spec
variable (rom ram : ByteArray) (io : Io) (rule : UInt8) (pos : UInt32) (par : UInt8) (a x y s p e : UInt8) (pc : UInt16)

theorem Calm.add {pos : UInt32} {d : Nat} (h : Calm pos d) (n : UInt32) (r : Nat) (hn : n.toNat + r ≤ d) : Calm (pos + n) r := by
  unfold Calm at *
  have : (pos + n).toNat = pos.toNat + n.toNat := by rw [UInt32.toNat_add]; omega
  omega

theorem ea_spec {α : Type} (m : Mode) (w : Bool) (k : UInt16 → UInt16 → UInt32 → UInt8 → α) (stop : Unit → α)
    (h0 : pc ≥ 0x8000) (h1 : pc + 1 ≥ 0x8000) (c : Calm pos 21) :
    eaF rom ram x y pc m w k stop = stop () ∨ ∃ ad pc' n q,
      eaF rom ram x y pc m w k stop = k ad pc' n q ∧ n.toNat ≤ 12 ∧
      Core.ea (⟨a, x, y, s, p, e, pc, qs rom ram io rule pos par⟩ : Machine) m w =
        (ad, ⟨a, x, y, s, p, e, pc', qs rom ram io rule (pos + n) (par ^^^ q)⟩) := by
  have c0 : Calm pos 3 := c.le (by decide)
  have c1 : Calm (pos + 3) 3 := c.add 3 3 (by decide)
  have c2 : Calm (pos + 6) 3 := c.add 6 3 (by decide)
  have c3 : Calm (pos + 9) 3 := c.add 9 3 (by decide)
  have i0 := isMem_rom _ h0
  have i1 := isMem_rom _ h1
  have d0 := fun ram => mem_code rom ram _ h0
  have d1 := fun ram => mem_code rom ram _ h1
  have p2 : pc + 1 + 1 = pc + 2 := by rw [UInt16.add_assoc]; rfl
  have q2 : pos + 3 + 3 = pos + 6 := by rw [UInt32.add_assoc]; rfl
  have q3 : pos + 6 + 3 = pos + 9 := by rw [UInt32.add_assoc]; rfl
  have q4 : pos + 9 + 3 = pos + 12 := by rw [UInt32.add_assoc]; rfl
  have r2 : ∀ q : UInt8, q ^^^ 1 ^^^ 1 = q := fun q => by rw [UInt8.xor_assoc, u11, UInt8.xor_zero]
  cases m
  case imm => exact .inr ⟨_, _, _, _, rfl, by decide, by simp only [Core.ea, UInt32.add_zero, UInt8.xor_zero]⟩
  case zp => exact .inr ⟨_, _, _, _, rfl, by decide, by simp only [Core.ea, Core.fetch, read_q, i0, c0, d0]⟩
  case zpx | zpy =>
    exact .inr ⟨_, _, _, _, rfl, by decide, by
      simp only [Core.ea, Core.fetch, Core.zpIdx, read_q, idle_q, i0, c0, c1, d0, zp_idle, q2, r2, UInt8.xor_zero]⟩
  case abs =>
    exact .inr ⟨_, _, _, _, rfl, by decide, by
      simp only [Core.ea, Core.fetch, Core.fetch16, read_q, i0, i1, c0, c1, d0, d1, p2, q2, r2, UInt8.xor_zero]⟩
  case inx =>
    exact .inr ⟨_, _, _, _, rfl, by decide, by
      simp only [Core.ea, Core.fetch, read_q, idle_q, i0, c0, c1, c2, c3, d0, zp_mem, mem_zp, zp_idle, q2, q3, q4, r2, UInt8.xor_zero]⟩
  case abx | aby =>
    simp only [eaF, Core.ea, Core.fetch, Core.index, read_q, i0, i1, c0, c1, d0, d1, p2, q2, r2]
    split
    · split
      · next hi => exact .inr ⟨_, _, _, _, rfl, by decide, by simp only [idle_q, hi, c2, q3]⟩
      · exact .inl rfl
    · exact .inr ⟨_, _, _, _, rfl, by decide, by simp only [UInt8.xor_zero]⟩
  case iny =>
    simp only [eaF, Core.ea, Core.fetch, Core.index, read_q, i0, c0, c1, c2, d0, zp_mem, mem_zp, q2, q3, r2]
    split
    · split
      · next hi => exact .inr ⟨_, _, _, _, rfl, by decide, by simp only [idle_q, hi, c3, q4, r2, UInt8.xor_zero]⟩
      · exact .inl rfl
    · exact .inr ⟨_, _, _, _, rfl, by decide, rfl⟩

theorem rd_spec {α : Type} (o : RdOp) (v : UInt8) (k : UInt8 → UInt8 → UInt8 → UInt8 → α) :
    ∃ a' x' y' p', rdF o a x y p v k = k a' x' y' p' ∧
      ∀ b : Sys, Core.rdOp ⟨a, x, y, s, p, e, pc, b⟩ o v = ⟨a', x', y', s, p', e, pc, b⟩ := by
  cases o <;> exact ⟨_, _, _, _, rfl, fun _ => rfl⟩
theorem mw_spec {α : Type} (o : MwOp) (v : UInt8) (k : UInt8 → UInt8 → α) :
    ∃ r p', mwF o p v k = k r p' ∧ Core.mwOp o p v = (r, p') := by
  cases o <;> exact ⟨_, _, rfl, rfl⟩
theorem im_spec {α : Type} (o : ImOp) (k : UInt8 → UInt8 → UInt8 → UInt8 → UInt8 → α) :
    ∃ a' x' y' s' p', imF o a x y s p k = k a' x' y' s' p' ∧
      ∀ b : Sys, Core.imOp ⟨a, x, y, s, p, e, pc, b⟩ o = ⟨a', x', y', s', p', e, pc, b⟩ := by
  cases o <;> exact ⟨_, _, _, _, _, rfl, fun _ => rfl⟩
end Spec

/-- **One instruction.** -/
theorem one_spec {α : Type} (rom ram : ByteArray) (io : Io) (rule : UInt8) (pos : UInt32) (par : UInt8) (a x y s p e : UInt8) (pc : UInt16)
    (k kw : ByteArray → UInt8 → UInt8 → UInt8 → UInt8 → UInt8 → UInt8 → UInt16 → UInt32 → UInt8 → α) (stop : Unit → α)
    (hpc : Pc pc) (c : Calm pos 24) :
    oneF rom ram a x y s p pc k kw stop = stop () ∨ ∃ ram' a' x' y' s' p' e' pc' n q,
      ((oneF rom ram a x y s p pc k kw stop = k ram' a' x' y' s' p' e' pc' n q ∧ ram' = ram) ∨
        oneF rom ram a x y s p pc k kw stop = kw ram' a' x' y' s' p' e' pc' n q) ∧
      e' ≤ 1 ∧ n.toNat ≤ 24 ∧
      Core.step (⟨a, x, y, s, p, e, pc, qs rom ram io rule pos par⟩ : Machine) =
        ⟨a', x', y', s', p', e', pc', qs rom ram' io rule (pos + n) (par ^^^ q)⟩ := by
  have h0 := hpc.at 0 (by decide)
  rw [show pc + 0 = pc from UInt16.add_zero _] at h0
  have h1 := hpc.at 1 (by decide)
  have h2 := hpc.at 2 (by decide)
  have i0 := isMem_rom _ h0
  have i1 := isMem_rom _ h1
  have i2 := isMem_rom _ h2
  have j1 := idleOk_mem _ i1
  have j2 := idleOk_mem _ i2
  have d0 := fun ram => mem_code rom ram _ h0
  have d1 := fun ram => mem_code rom ram _ h1
  have d2 := fun ram => mem_code rom ram _ h2
  have p2 : pc + 1 + 1 = pc + 2 := by rw [UInt16.add_assoc]; rfl
  have c0 : Calm pos 3 := c.le (by decide)
  have c1 : Calm (pos + 3) 3 := c.add 3 3 (by decide)
  have c2 : Calm (pos + 6) 3 := c.add 6 3 (by decide)
  have c3 : Calm (pos + 9) 3 := c.add 9 3 (by decide)
  have c4 : Calm (pos + 12) 3 := c.add 12 3 (by decide)
  have c5 : Calm (pos + 15) 3 := c.add 15 3 (by decide)
  have q2 : pos + 3 + 3 = pos + 6 := by rw [UInt32.add_assoc]; rfl
  have q3 : pos + 6 + 3 = pos + 9 := by rw [UInt32.add_assoc]; rfl
  have q4 : pos + 9 + 3 = pos + 12 := by rw [UInt32.add_assoc]; rfl
  have q5 : pos + 12 + 3 = pos + 15 := by rw [UInt32.add_assoc]; rfl
  have q6 : pos + 15 + 3 = pos + 18 := by rw [UInt32.add_assoc]; rfl
  have r2 : ∀ q : UInt8, q ^^^ 1 ^^^ 1 = q := fun q => by rw [UInt8.xor_assoc, u11, UInt8.xor_zero]
  have hs : Core.step (⟨a, x, y, s, p, e, pc, qs rom ram io rule pos par⟩ : Machine) =
      Core.exec (⟨a, x, y, s, p, 0, pc + 1, qs rom ram io rule (pos + 3) (par ^^^ 1)⟩ : Machine) (code rom pc) := by
    unfold Core.step Core.fetch
    simp only [read_q, i0, c0, d0]
  rw [hs]; clear hs
  -- after the effective address
  have aft : ∀ n : UInt32, n.toNat ≤ 12 → Calm (pos + 3 + n) 3 ∧ Calm (pos + 3 + n + 3) 3 ∧ Calm (pos + 3 + n + 3 + 3) 3 ∧
      pos + 3 + n + 3 = pos + (n + 6) ∧ pos + 3 + n + 3 + 3 + 3 = pos + (n + 12) ∧ (n + 6).toNat ≤ 24 ∧ (n + 12).toNat ≤ 24 := by
    intro n hn
    have a1 : pos + 3 + n + 3 = pos + (n + 6) := by
      rw [UInt32.add_assoc, UInt32.add_assoc]; congr 1; rw [UInt32.add_comm 3 (n + 3), UInt32.add_assoc]; rfl
    have a0 : pos + 3 + n = pos + (n + 3) := by rw [UInt32.add_assoc, UInt32.add_comm 3 n]
    have a2 : pos + (n + 6) + 3 = pos + (n + 9) := by rw [UInt32.add_assoc, UInt32.add_assoc]; rfl
    have a3 : pos + (n + 9) + 3 = pos + (n + 12) := by rw [UInt32.add_assoc, UInt32.add_assoc]; rfl
    have t : ∀ j : UInt32, j.toNat ≤ 12 → (n + j).toNat = n.toNat + j.toNat := fun j hj => by rw [UInt32.toNat_add]; omega
    have t3 := t 3 (by decide); have t6 := t 6 (by decide); have t9 := t 9 (by decide); have t12 := t 12 (by decide)
    change _ = _ + 3 at t3; change _ = _ + 6 at t6; change _ = _ + 9 at t9; change _ = _ + 12 at t12
    rw [a1, a0, a2, a3]
    exact ⟨c.add _ 3 (by omega), c.add _ 3 (by omega), c.add _ 3 (by omega), rfl, rfl, by omega, by omega⟩
  have x3 : ∀ q : UInt8, par ^^^ 1 ^^^ q ^^^ 1 = par ^^^ q := fun q => by
    rw [UInt8.xor_assoc, UInt8.xor_comm q 1, ← UInt8.xor_assoc, r2]
  have ce : Calm (pos + 3) 21 := c.add 3 21 (by decide)
  unfold oneF Core.exec
  cases hop : decode (code rom pc) with
  | rd o m =>
    dsimp only
    rcases ea_spec rom ram io rule (pos + 3) (par ^^^ 1) a x y s p 0 (pc + 1) m false
      (fun ad pc n q => if isMem ad then rdF o a x y p (mem rom ram ad) fun a x y p => k ram a x y s p 0 pc (n + 6) q else stop ())
      stop h1 (by rw [p2]; exact h2) ce with h | ⟨ad, pc', n, q, h, hn, he⟩
    · exact .inl h
    · rw [h, he]
      obtain ⟨b1, _, _, b4, _, b6, _⟩ := aft n hn
      dsimp only
      split
      · next hm =>
        obtain ⟨a', x', y', p', f1, f2⟩ := rd_spec a x y s p 0 pc' o (mem rom ram ad) (fun a x y p => k ram a x y s p 0 pc' (n + 6) q)
        refine .inr ⟨ram, a', x', y', s, p', 0, pc', n + 6, q, .inl ⟨f1, rfl⟩, by decide, b6, ?_⟩
        simp only [read_q, hm, b1]
        rw [f2, b4, x3]
      · exact .inl rfl
  | st o m =>
    dsimp only
    rcases ea_spec rom ram io rule (pos + 3) (par ^^^ 1) a x y s p 0 (pc + 1) m true
      (fun ad pc n q =>
        let v := stF o a x y
        if ad < 0x2000 then kw (Sys.put ram (ad &&& 0x7FF) v) a x y s p 0 pc (n + 6) q
        else if isSound ad v then k ram a x y s p 0 pc (n + 6) q else stop ())
      stop h1 (by rw [p2]; exact h2) ce with h | ⟨ad, pc', n, q, h, hn, he⟩
    · exact .inl h
    · rw [h, he]
      obtain ⟨b1, _, _, b4, _, b6, _⟩ := aft n hn
      dsimp only
      split
      · next hm =>
        refine .inr ⟨_, a, x, y, s, p, 0, pc', n + 6, q, .inr rfl, by decide, b6, ?_⟩
        cases o <;> exact (write_q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm b1).trans (by rw [b4, x3]; rfl)
      · split
        · next hm =>
          refine .inr ⟨ram, a, x, y, s, p, 0, pc', n + 6, q, .inl ⟨rfl, rfl⟩, by decide, b6, ?_⟩
          cases o <;> exact (write_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm b1).trans (by rw [b4, x3])
        · exact .inl rfl
  | mw o m =>
    dsimp only
    rcases ea_spec rom ram io rule (pos + 3) (par ^^^ 1) a x y s p 0 (pc + 1) m true
      (fun ad pc n q => if ad < 0x2000 then
          let v := low ram ad
          mwF o p v fun r p => kw (Sys.put (Sys.put ram (ad &&& 0x7FF) v) (ad &&& 0x7FF) r) a x y s p 0 pc (n + 12) q
        else stop ())
      stop h1 (by rw [p2]; exact h2) ce with h | ⟨ad, pc', n, q, h, hn, he⟩
    · exact .inl h
    · rw [h, he]
      obtain ⟨b1, b2, b3, _, b5, _, b7⟩ := aft n hn
      dsimp only
      split
      · next hm =>
        obtain ⟨r', p', f1, f2⟩ := mw_spec p o (low ram ad)
          (fun r p => kw (Sys.put (Sys.put ram (ad &&& 0x7FF) (low ram ad)) (ad &&& 0x7FF) r) a x y s p 0 pc' (n + 12) q)
        refine .inr ⟨_, a, x, y, s, p', 0, pc', n + 12, q, .inr f1, by decide, b7, ?_⟩
        simp only [read_q, lt_mem hm, b1, mem_low _ _ _ hm, write_q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm b2, f2]
        rw [write2_q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm b3, b5, r2, x3]
      · exact .inl rfl
  | ac o =>
    dsimp only
    obtain ⟨r', p', f1, f2⟩ := mw_spec p o a (fun r p => k ram r x y s p 0 (pc + 1) 6 0)
    refine .inr ⟨ram, r', x, y, s, p', 0, pc + 1, 6, 0, .inl ⟨f1, rfl⟩, by decide, by decide, ?_⟩
    simp only [idle_q, j1, c1, f2, q2, r2, UInt8.xor_zero]
  | im o =>
    dsimp only
    obtain ⟨a', x', y', s', p', f1, f2⟩ := im_spec a x y s p 0 (pc + 1) o (fun a x y s p => k ram a x y s p 0 (pc + 1) 6 0)
    refine .inr ⟨ram, a', x', y', s', p', 0, pc + 1, 6, 0, .inl ⟨f1, rfl⟩, by decide, by decide, ?_⟩
    simp only [idle_q, j1, c1, f2, q2, r2, UInt8.xor_zero]
  | br mask want =>
    simp only [Core.branch, Core.fetch, read_q, i1, c1, d1, p2, q2, r2]
    split
    · split
      · next hg =>
        split
        · next hi =>
          refine .inr ⟨ram, a, x, y, s, p, 0, _, 12, 0, .inl ⟨rfl, rfl⟩, by decide, by decide, ?_⟩
          simp only [idle_q, j2, hi, c2, c3, q3, q4, r2, UInt8.xor_zero, hg, ite_true]
        · exact .inl rfl
      · next hg =>
        refine .inr ⟨ram, a, x, y, s, p, 1, _, 9, 1, .inl ⟨rfl, rfl⟩, by decide, by decide, ?_⟩
        simp only [idle_q, j2, c2, q3, hg]
        simp
    · exact .inr ⟨ram, a, x, y, s, p, 0, _, 6, 0, .inl ⟨rfl, rfl⟩, by decide, by decide, by simp only [UInt8.xor_zero]⟩
  | jmp =>
    refine .inr ⟨ram, a, x, y, s, p, 0, _, 9, 1, .inl ⟨rfl, rfl⟩, by decide, by decide, ?_⟩
    simp only [Core.fetch16, Core.fetch, read_q, i1, i2, c1, c2, d1, d2, p2, q2, q3, r2]
  | jmpi =>
    dsimp only
    split
    · next hm =>
      rw [Bool.and_eq_true] at hm
      refine .inr ⟨ram, a, x, y, s, p, 0, _, 15, 1, .inl ⟨rfl, rfl⟩, by decide, by decide, ?_⟩
      simp only [Core.fetch16, Core.fetch, read_q, i1, i2, c1, c2, c3, c4, d1, d2, p2, q2, q3, q4, q5, r2, hm.1, hm.2]
    · exact .inl rfl
  | jsr =>
    refine .inr ⟨_, a, x, y, _, p, 0, _, 18, 0, .inr rfl, by decide, by decide, ?_⟩
    have e1 : ∀ m : Machine, Core.stack m = stk m.s := fun _ => rfl
    have e2 : ∀ s : UInt8, (0x100 ||| s.toUInt16 : UInt16) = stk s := fun _ => rfl
    simp only [Core.fetch, Core.push, e1, e2, read_q, idle_q, i1, i2, c1, c2, c3, c4, c5, d1, d2, p2, q2, q3, q4, q5, q6, r2, stk_idle,
      write_q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (stk_lt _), UInt8.xor_zero]
  | rts =>
    dsimp only
    split
    · next hm =>
      refine .inr ⟨ram, a, x, y, _, p, 0, _, 18, 0, .inl ⟨rfl, rfl⟩, by decide, by decide, ?_⟩
      have e1 : ∀ m : Machine, Core.stack m = stk m.s := fun _ => rfl
      have e2 : ∀ s : UInt8, (0x100 ||| s.toUInt16 : UInt16) = stk s := fun _ => rfl
      simp only [Core.pop, e1, e2, read_q, idle_q, j1, c1, c2, c3, c4, c5, q2, q3, q4, q5, q6, r2, stk_idle, stk_mem, mem_stk, hm, UInt8.xor_zero]
    · exact .inl rfl
  | pha =>
    refine .inr ⟨_, a, x, y, _, p, 0, _, 9, 1, .inr rfl, by decide, by decide, ?_⟩
    have e2 : ∀ s : UInt8, (0x100 ||| s.toUInt16 : UInt16) = stk s := fun _ => rfl
    simp only [Core.push, e2, idle_q, j1, c1, c2, q2, q3, r2, write_q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (stk_lt _)]
  | php =>
    refine .inr ⟨_, a, x, y, _, p, 0, _, 9, 1, .inr rfl, by decide, by decide, ?_⟩
    have e2 : ∀ s : UInt8, (0x100 ||| s.toUInt16 : UInt16) = stk s := fun _ => rfl
    simp only [Core.push, e2, idle_q, j1, c1, c2, q2, q3, r2, write_q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (stk_lt _)]
  | pla =>
    refine .inr ⟨ram, _, x, y, _, _, 0, _, 12, 0, .inl ⟨rfl, rfl⟩, by decide, by decide, ?_⟩
    have e1 : ∀ m : Machine, Core.stack m = stk m.s := fun _ => rfl
    have e2 : ∀ s : UInt8, (0x100 ||| s.toUInt16 : UInt16) = stk s := fun _ => rfl
    simp only [Core.pop, e1, e2, read_q, idle_q, j1, c1, c2, c3, q2, q3, q4, r2, stk_idle, stk_mem, mem_stk, UInt8.xor_zero]
  | plp =>
    refine .inr ⟨ram, a, x, y, _, _, 0, _, 12, 0, .inl ⟨rfl, rfl⟩, by decide, by decide, ?_⟩
    have e1 : ∀ m : Machine, Core.stack m = stk m.s := fun _ => rfl
    have e2 : ∀ s : UInt8, (0x100 ||| s.toUInt16 : UInt16) = stk s := fun _ => rfl
    simp only [Core.pop, e1, e2, read_q, idle_q, j1, c1, c2, c3, q2, q3, q4, r2, stk_idle, stk_mem, mem_stk, UInt8.xor_zero]
  | _ => exact .inl rfl

/-! ### The loop -/

/-- the hardware is as in `qs`, and `early` is a flag -/
def quiet (m : Machine) : Bool :=
  m.bus.nmi == 0 && m.bus.due == 0 && m.bus.vague == 0 && m.bus.fault == 0 && m.early ≤ 1

theorem qs_eq (b : Sys) (h1 : b.nmi = 0) (h2 : b.due = 0) (h3 : b.vague = 0) (h4 : b.fault = 0) :
    qs b.rom b.ram b.io b.rule b.pos b.par = b := by
  cases b; cases h1; cases h2; cases h3; cases h4; rfl

/-- the next position at which the picture unit does something -/
@[inline] def limit (pos : UInt32) : UInt32 :=
  if pos < 81842 then 81842 else if pos < 82184 then 82184 else if pos < 89004 then 89004 else if pos < 89342 then 89342 else 0

def Lim (pos lim : UInt32) : Prop := pos.toNat < lim.toNat →
  lim.toNat = 81842 ∨ (81842 ≤ pos.toNat ∧ lim.toNat = 82184) ∨ (82184 ≤ pos.toNat ∧ lim.toNat = 89004) ∨
  (89004 ≤ pos.toNat ∧ lim.toNat = 89342)
theorem lim_limit (pos : UInt32) : Lim pos (limit pos) := by
  unfold Lim limit
  have e1 : (81842 : UInt32).toNat = 81842 := rfl
  have e2 : (82184 : UInt32).toNat = 82184 := rfl
  have e3 : (89004 : UInt32).toNat = 89004 := rfl
  have e4 : (89342 : UInt32).toNat = 89342 := rfl
  have e5 : (0 : UInt32).toNat = 0 := rfl
  simp only [UInt32.lt_iff_toNat_lt, e1, e2, e3, e4]
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split <;> omega
theorem Lim.small {pos lim : UInt32} (h : Lim pos lim) (hp : pos.toNat < lim.toNat) : lim.toNat ≤ 89342 := by
  unfold Lim at h; omega
theorem Lim.calm {pos lim : UInt32} (h : Lim pos lim) (hp : pos.toNat + 24 < lim.toNat) : Calm pos 24 := by
  unfold Lim at h; unfold Calm; omega
theorem Lim.next {pos lim : UInt32} (h : Lim pos lim) (hp : pos.toNat + 24 < lim.toNat) (n : UInt32) (hn : n.toNat ≤ 24) :
    Lim (pos + n) lim := by
  have := h.small (by omega)
  have t : (pos + n).toNat = pos.toNat + n.toNat := by rw [UInt32.toNat_add]; omega
  unfold Lim at *; omega

section Run
variable (okR : ByteArray → Bool) (maskR : ByteArray → Nat)

/-- Whole instructions on plain values, as long as possible.  Returns the steps left, the state and the mask bits. -/
@[specialize] def run (rom : ByteArray) (io : Io) (rule : UInt8) (lim : UInt32) :
    Nat → ByteArray → UInt8 → UInt8 → UInt8 → UInt8 → UInt8 → UInt8 → UInt16 → UInt32 → UInt8 → Nat → Nat × Machine × Nat
  | 0, ram, a, x, y, s, p, e, pc, pos, par, acc => (0, ⟨a, x, y, s, p, e, pc, qs rom ram io rule pos par⟩, acc)
  | k + 1, ram, a, x, y, s, p, e, pc, pos, par, acc =>
    if pos < lim && 24 < lim - pos && p &&& 4 != 0 && 0x8000 ≤ pc && pc ≤ 0xFFFC && pc != 0xAA37 && pc != 0xAA4D then
      oneF rom ram a x y s p pc
        (fun ram a x y s p e pc n q => run rom io rule lim k ram a x y s p e pc (pos + n) (par ^^^ q) acc)
        (fun ram a x y s p e pc n q =>
          if okR ram then run rom io rule lim k ram a x y s p e pc (pos + n) (par ^^^ q) (acc ||| maskR ram)
          else (k, ⟨a, x, y, s, p, e, pc, qs rom ram io rule (pos + n) (par ^^^ q)⟩, acc))
        (fun _ => (k + 1, ⟨a, x, y, s, p, e, pc, qs rom ram io rule pos par⟩, acc))
    else (k + 1, ⟨a, x, y, s, p, e, pc, qs rom ram io rule pos par⟩, acc)

variable (ok : Machine → Bool) (mask : Machine → Nat)
variable (hok : ∀ m, ok m = (m.bus.fault == 0 && okR m.bus.ram)) (hmask : ∀ m, mask m = maskR m.bus.ram)
include hmask
omit hok in
theorem go_mask (k : Nat) (s : Machine) (acc : Nat) : nes.go ok mask k s (acc ||| maskR s.bus.ram) = nes.go ok mask k s acc := by
  rw [← hmask]
  cases k with
  | zero => rfl
  | succ k => unfold Clocked.go; simp only [or_same]
include hok

theorem run_eq (rom : ByteArray) (io : Io) (rule : UInt8) (lim : UInt32) : ∀ k ram a x y s p e pc pos par acc,
    okR ram = true → acc ||| maskR ram = acc → e ≤ 1 → Lim pos lim →
    let r := run okR maskR rom io rule lim k ram a x y s p e pc pos par acc
    r.1 ≤ k ∧ nes.go ok mask r.1 r.2.1 r.2.2 = nes.go ok mask k ⟨a, x, y, s, p, e, pc, qs rom ram io rule pos par⟩ acc := by
  intro k
  induction k with
  | zero => intros; exact ⟨Nat.le_refl _, rfl⟩
  | succ k ih =>
    intro ram a x y s p e pc pos par acc h1 h2 h3 h4
    unfold run
    split
    case isFalse => exact ⟨Nat.le_refl _, rfl⟩
    next hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hc
    obtain ⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, _⟩, _⟩ := hc
    have hp : pos.toNat + 24 < lim.toNat := by
      have c1' := UInt32.lt_iff_toNat_lt.1 c1
      have c2' := UInt32.lt_iff_toNat_lt.1 c2
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.2 (by omega))] at c2'
      change 24 < _ at c2'; omega
    have hpc : Pc pc := ⟨UInt16.le_iff_toNat_le.1 c4, UInt16.le_iff_toNat_le.1 c5⟩
    have okM : ok ⟨a, x, y, s, p, e, pc, qs rom ram io rule pos par⟩ = true := by rw [hok]; exact h1
    have st : Machine.step ⟨a, x, y, s, p, e, pc, qs rom ram io rule pos par⟩ =
        let m := Core.step (⟨a, x, y, s, p, e, pc, qs rom ram io rule pos par⟩ : Machine)
        if m.bus.vague == 0 then m else Machine.markVague m (m.bus.peek pc) := by
      unfold Machine.step
      rw [ite_eq_right (show ¬ (p &&& 4 == 0) = true by simpa using c3),
        ite_eq_right (no_nmi (m := ⟨a, x, y, s, p, e, pc, qs rom ram io rule pos par⟩) rfl h3)]
      exact ite_eq_left (show ((0 : UInt8) == 0) = true by decide)
    have go1 := go_step ok mask (k := k) (acc := acc) okM (show ¬ Machine.due ⟨a, x, y, s, p, e, pc, qs rom ram io rule pos par⟩ = true by
      show ¬ (((0 : UInt8) == 1) = true); decide)
    rw [hmask] at go1
    change _ = nes.go ok mask k _ (acc ||| maskR ram) at go1
    rw [h2] at go1
    rcases one_spec rom ram io rule pos par a x y s p e pc
        (fun ram a x y s p e pc n q => run okR maskR rom io rule lim k ram a x y s p e pc (pos + n) (par ^^^ q) acc)
        (fun ram a x y s p e pc n q =>
          if okR ram then run okR maskR rom io rule lim k ram a x y s p e pc (pos + n) (par ^^^ q) (acc ||| maskR ram)
          else (k, ⟨a, x, y, s, p, e, pc, qs rom ram io rule (pos + n) (par ^^^ q)⟩, acc))
        (fun _ => (k + 1, ⟨a, x, y, s, p, e, pc, qs rom ram io rule pos par⟩, acc)) hpc (h4.calm hp)
      with h | ⟨ram', a', x', y', s', p', e', pc', n, q, h, he, hn, hs⟩
    · exact ⟨Nat.le_of_eq (congrArg (fun r : Nat × Machine × Nat => r.1) h), congrArg (fun r : Nat × Machine × Nat => nes.go ok mask r.1 r.2.1 r.2.2) h⟩
    · rw [hs] at st
      change _ = (⟨a', x', y', s', p', e', pc', qs rom ram' io rule (pos + n) (par ^^^ q)⟩ : Machine) at st
      rw [go1, st]
      rcases h with ⟨h, rfl⟩ | h
      · rw [h]
        obtain ⟨i1, i2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ h1 h2 he (h4.next hp n hn)
        exact ⟨Nat.le_succ_of_le i1, i2⟩
      · rw [h]
        dsimp only
        by_cases hk : okR ram' = true
        · rw [ite_eq_left hk]
          obtain ⟨i1, i2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ hk (or_same _ _) he (h4.next hp n hn)
          exact ⟨Nat.le_succ_of_le i1, i2.trans
            (go_mask maskR ok mask hmask k ⟨a', x', y', s', p', e', pc', qs rom ram' io rule (pos + n) (par ^^^ q)⟩ acc)⟩
        · rw [ite_eq_right hk]; exact ⟨Nat.le_succ k, rfl⟩

/-- `run`, if the state allows it -/
@[specialize] def enter (k : Nat) (m : Machine) (acc : Nat) : Nat × Machine × Nat :=
  if quiet m && okR m.bus.ram then
    let ⟨a, x, y, s, p, e, pc, ⟨rom, ram, io, pos, par, _, rule, _, _, _⟩⟩ := m
    run okR maskR rom io rule (limit pos) k ram a x y s p e pc pos par (acc ||| maskR ram)
  else (k, m, acc)

theorem enter_eq (k : Nat) (m : Machine) (acc : Nat) :
    let r := enter okR maskR k m acc
    r.1 ≤ k ∧ nes.go ok mask r.1 r.2.1 r.2.2 = nes.go ok mask k m acc := by
  unfold enter
  split
  · next h =>
    simp only [quiet, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    obtain ⟨a, x, y, s, p, e, pc, ⟨rom, ram, io, pos, par, nmi, rule, due, vague, fault⟩⟩ := m
    cases h1; cases h2; cases h3; cases h4
    dsimp only
    obtain ⟨i1, i2⟩ := run_eq okR maskR ok mask hok hmask rom io rule _ k _ _ _ _ _ _ _ _ _ _ _ h6 (or_same acc (maskR ram)) h5 (lim_limit pos)
    exact ⟨i1, i2.trans (go_mask maskR ok mask hmask k ⟨a, x, y, s, p, e, pc, qs rom ram io rule pos par⟩ acc)⟩
  · exact ⟨Nat.le_refl _, rfl⟩

omit hok hmask in
/-- `Clocked.go nes`, faster -/
@[specialize] def goQ (k : Nat) (s : Machine) (acc : Nat) : Option (Machine × Nat) :=
  match k with
  | 0 => none
  | k + 1 =>
    if ok s then
      let acc := acc ||| mask s
      if Machine.due s then some (s, acc)
      else
        let n := roundsOf (k + 1) s
        if n = 0 then
          match enter okR maskR k (Machine.step s) acc with
          | (k', s', acc') => if k' ≤ k then goQ k' s' acc' else none -- impossible: `enter_eq`
        else goQ (k + 1 - 2 * n) (after s (18 * UInt32.ofNat n)) acc
    else none
termination_by k
decreasing_by all_goals omega

omit hok hmask in
theorem blind_of_ram {α : Type} {g : Machine → α} (f : UInt8 → ByteArray → α) (h : ∀ m, g m = f m.bus.fault m.bus.ram) : Blind g := by
  intro m pc e d q; rw [h, h]; rfl

theorem goQ_eq (k : Nat) (s : Machine) (acc : Nat) : goQ okR maskR ok mask k s acc = nes.go ok mask k s acc := by
  have bok : Blind ok := blind_of_ram (fun f r => f == 0 && okR r) hok
  have bmask : Blind mask := blind_of_ram (fun _ r => maskR r) hmask
  induction k using Nat.strongRecOn generalizing s acc with
  | ind k ih =>
    -- `goF` is the same without `enter`
    rw [← goF_eq ok mask bok bmask]
    unfold goQ goF
    split
    · rfl
    next k =>
    split
    · dsimp only
      split
      · rfl
      · split
        · have E := enter_eq okR maskR ok mask hok hmask k (Machine.step s) (acc ||| mask s)
          generalize enter okR maskR k (Machine.step s) (acc ||| mask s) = r at E ⊢
          obtain ⟨k', s', acc'⟩ := r
          dsimp only at E ⊢
          rw [ite_eq_left E.1, ih k' (by have := E.1; omega), E.2, goF_eq ok mask bok bmask]
        · rw [ih _ (by omega), goF_eq ok mask bok bmask]
    · rfl

omit hok hmask in
/-- `Clocked.frames nes`, faster -/
@[specialize] def framesQ (fuel : Nat) : List UInt8 → Machine → Nat → Option (Machine × Nat)
  | [], s, acc => some (s, acc)
  | i :: is, s, acc =>
    if Machine.due s then
      match goQ okR maskR ok mask fuel (Machine.latch s i) acc with
      | some (s', acc') => framesQ fuel is s' acc'
      | none => none
    else none

theorem framesQ_eq (fuel : Nat) (is : List UInt8) (s : Machine) (acc : Nat) :
    framesQ okR maskR ok mask fuel is s acc = nes.frames ok mask fuel is s acc := by
  induction is generalizing s acc with
  | nil => rfl
  | cons i is ih =>
    unfold framesQ Clocked.frames
    rw [goQ_eq okR maskR ok mask hok hmask]
    show (if Machine.due s = true then _ else _) = (if Machine.due s = true then _ else _)
    split
    · rw [show nes.latch s i = Machine.latch s i from rfl]
      cases nes.go ok mask fuel (Machine.latch s i) acc with
      | none => rfl
      | some r => exact ih _ _
    · rfl

end Run
end Flat
end NES
