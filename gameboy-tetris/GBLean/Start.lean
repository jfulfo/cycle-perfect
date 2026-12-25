/-
  The start-up states, and the finite checks that lead every one of them to a
  state of the movie.

  A route: wait, press A+B+Select+Start (the game's own reset), wait, press it
  again, and join the movie at its 13th input byte.
-/
import GBLean.Transfer
import GBLean.Tetris
namespace GB
open Replay

deriving instance DecidableEq for Sys.Mem
deriving instance DecidableEq for Tr

/-! ### The start-up states -/

/-- the consoles covered, by their documented registers at hand-off -/
inductive Model where
  /-- DMG-0, the first Japanese Game Boy -/
  | dmg0
  /-- Game Boy, CPU versions A, B and C -/
  | dmgABC
  /-- Game Boy Pocket -/
  | mgb
deriving DecidableEq

/-- the CPU at hand-off, on some bus -/
def Model.cpu : Model → Sys → Machine
  | .dmg0,   u => ⟨0x01, 0x00, 0xFF, 0x13, 0x00, 0xC1, 0x84, 0x03, 0, 0, 0xFFFE, 0x0100, u⟩
  | .dmgABC, u => ⟨0x01, 0xB0, 0x00, 0x13, 0x00, 0xD8, 0x01, 0x4D, 0, 0, 0xFFFE, 0x0100, u⟩
  | .mgb,    u => ⟨0xFF, 0xB0, 0x00, 0x13, 0x00, 0xD8, 0x01, 0x4D, 0, 0, 0xFFFE, 0x0100, u⟩

/-- `n` M-cycles of the hardware alone -/
def Sys.ticks : Nat → Sys → Sys
  | 0, s => s
  | n + 1, s => ticks n s.tick

/-- Everything that may differ from one power-on to the next. -/
structure Start where
  model : Model
  /-- the 16-bit divider -/
  div   : UInt16
  /-- how many M-cycles the picture is ahead of the usual hand-off (line 153,
  M-cycle 99): any position within the frame of 17556 M-cycles -/
  pos   : Nat
  hpos  : pos < 17556
  /-- the contents of video RAM, work RAM, high RAM and sprite memory -/
  vram  : ByteArray
  wram  : ByteArray
  hram  : ByteArray
  oam   : ByteArray
  hvram : vram.size = 0x2000
  hwram : wram.size = 0x2000
  hhram : hram.size = 0x7F
  hoam  : oam.size = 0xA0

/-- the hardware at hand-off with all memory 0 and the divider 0. The first
joypad byte is taken at once, the second after `17556 - c` M-cycles, and from
then on one every 17556 M-cycles. -/
def handOff (rom : ByteArray) (pos c : Nat) : Sys :=
  let u := Sys.ticks pos (Machine.powerOn rom 0).bus
  { u with fault := 0, ifl := 1, div := 0, clk := frameLen + c.toUInt32
           vram := ByteArray.mk (Array.replicate 0x2000 0), wram := ByteArray.mk (Array.replicate 0x2000 0)
           hram := ByteArray.mk (Array.replicate 0x80 0), oam := ByteArray.mk (Array.replicate 0xA0 0) }

/-- **The console at hand-off**, when the boot ROM has just jumped to the cartridge. -/
def Start.machine (rom : ByteArray) (x : Start) (c : Nat) : Machine :=
  x.model.cpu { handOff rom x.pos c with div := x.div, vram := x.vram, wram := x.wram, hram := x.hram.push 0, oam := x.oam }

/-! ### The tracked start -/

/-- every byte unwritten (the last byte of `hram` is not memory) -/
def allUn : Sys.Mem := ⟨ByteArray.mk (Array.replicate 0x2000 1), ByteArray.mk (Array.replicate 0x2000 1),
  ByteArray.mk ((Array.replicate 0x7F 1).push 0), ByteArray.mk (Array.replicate 0xA0 1)⟩

def trStart (rom : ByteArray) (mo : Model) (pos c : Nat) : Core Tr :=
  let m := mo.cpu (handOff rom pos c)
  m.on ⟨m.bus, allUn, true, false⟩

theorem agree_rep (n : Nat) (y : ByteArray) (h : y.size = n) :
    Agree1 (ByteArray.mk (Array.replicate n 1)) (ByteArray.mk (Array.replicate n 0)) y := by
  refine ⟨by rw [h]; simp [ByteArray.size], fun i hi => ?_⟩
  rw [ba_get] at hi
  by_cases hn : i < n
  · simp [hn] at hi
  · rw [ba_get, ba_get, Array.getElem?_eq_none (by simp; omega),
      Array.getElem?_eq_none (by have : y.data.size = n := h; omega)]

theorem start_rel (rom : ByteArray) (x : Start) (c : Nat) :
    ∃ b, x.machine rom c = (trStart rom x.model x.pos c).on b ∧ Tr.Rel x.div (trStart rom x.model x.pos c).bus b := by
  refine ⟨{ handOff rom x.pos c with div := x.div, vram := x.vram, wram := x.wram, hram := x.hram.push 0, oam := x.oam }, ?_, ?_⟩
  · unfold Start.machine trStart; cases x.model <;> rfl
  · have hb : (trStart rom x.model x.pos c).bus = ⟨handOff rom x.pos c, allUn, true, false⟩ := by
      unfold trStart; cases x.model <;> rfl
    rw [hb]
    refine ⟨⟨x.vram, x.wram, x.hram.push 0, x.oam⟩, ?_, ?_⟩
    · simp only [Sys.addDiv, Sys.putMem, handOff, Sys.mk.injEq, true_and, and_true]
      exact (UInt16.zero_add _).symm
    · simp only [ite_true]
      refine ⟨agree_rep _ _ x.hvram, agree_rep _ _ x.hwram, ?_, agree_rep _ _ x.hoam⟩
      have hs : x.hram.data.size = 0x7F := x.hhram
      refine ⟨by simp [handOff, Sys.mem, ByteArray.size, ByteArray.push, hs], fun i hi => ?_⟩
      rw [ba_get] at hi
      show (ByteArray.mk (Array.replicate 0x80 0)).get! i = (x.hram.push 0).get! i
      rw [ba_get, ba_get]
      by_cases h1 : i < 0x7F
      · simp [allUn, Array.getElem?_push, h1, Nat.ne_of_lt h1] at hi
      · by_cases h2 : i = 0x7F
        · subst h2
          have e : (x.hram.push 0).data[0x7F]? = some 0 := by
            have hp : (x.hram.push 0).data = x.hram.data.push 0 := by cases x.hram; rfl
            rw [hp, Array.getElem?_push, hs]; simp
          rw [e]; simp
        · rw [Array.getElem?_eq_none (by simp; omega), Array.getElem?_eq_none (by simp [ByteArray.push, hs]; omega)]

/-! ### Running the tracked machine -/

def zeros (n : Nat) : List UInt8 := List.replicate n 0

/-- the state after some joypad bytes, if nothing was noted on the way -/
def runT (is : List UInt8) (t : Core Tr) : Option (Core Tr) :=
  (tracked.frames okT (fun _ => 0) frameFuel is t 0).map (·.1)

/-- same state but for the divider, which is ahead by `d` -/
def sameBut (r t : Core Tr) (d : UInt16) : Bool :=
  r.bus.s.div - t.bus.s.div == d && decide (setDiv r t.bus.s.div = t)

theorem reach_run {t r t' : Core Tr} {is : List UInt8} {d : UInt16}
    (h : runT is t = some r) (he : sameBut r t' d = true) : Reach t t' d := by
  unfold runT at h
  cases hf : tracked.frames okT (fun _ => 0) frameFuel is t 0 with
  | none => rw [hf] at h; cases h
  | some p =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    simp only [sameBut, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
    rw [← he.1]
    exact reach_of_run (r := p.1) (acc := p.2) hf he.2

theorem reach_run0 {t r : Core Tr} {is : List UInt8} (h : runT is t = some r) : Reach t r 0 :=
  reach_run h (by simp [sameBut]; rfl)

/-- where Init switches the LCD off -/
def lcdOffPc : UInt16 := 0x023D

/-- M-cycles from hand-off until Init has switched the LCD off (a hint only) -/
def timeY (rom : ByteArray) (mo : Model) (pos : Nat) : Nat :=
  let s := handOff rom pos 0
  let rec go : Nat → Machine → Nat
    | 0, _ => 0
    | k + 1, m => if m.pc == lcdOffPc then (m.bus.clk - frameLen).toNat else go k m.step
  go 40000 (mo.cpu s)

/-- for a wanted phase: the delay `c`, and the number of joypad bytes up to the
`e`-th input moment after the LCD goes off -/
def aim (T φ e : Nat) : Nat × Nat :=
  let c := (17556 - (T + φ) % 17556) % 17556
  (c, (c + T + φ) / 17556 + e)

/-- a console with the usual picture position, `e` input moments after the LCD
goes off, input phase `φ` -/
def usual (rom : ByteArray) (mo : Model) (φ e : Nat) : Option (Core Tr) :=
  let (c, n) := aim (timeY rom mo 0) φ e
  runT (zeros n) (trStart rom mo 0 c)

def dummy (rom : ByteArray) : Core Tr := trStart rom .dmgABC 0 0
def EARLY : Nat := 1
def LATE : Nat := 11
/-- soon after the LCD goes off (one register still tells the models apart) -/
def mid (rom : ByteArray) (mo : Model) (φ : Nat) : Core Tr := (usual rom mo φ EARLY).getD (dummy rom)
/-- **The canonical state** for input phase `φ`: all memory has been written -/
def node (rom : ByteArray) (φ : Nat) : Core Tr := (usual rom .dmgABC φ LATE).getD (dummy rom)

/-! ### Check 1: every start reaches `mid`, whatever the picture position

One flag may differ: when Init writes the STAT register, the DMG requests a STAT
interrupt or not, depending on the picture (a documented bug of the chip). The
game clears the flag before it allows interrupts. So there are two early states. -/

def withIf (t : Core Tr) (v : UInt8) : Core Tr := t.on { t.bus with s := { t.bus.s with ifl := v } }
def flags : List UInt8 := [1, 3]

def startOk (rom : ByteArray) (T0 : Nat) (ms : List (Nat × Core Tr)) (mo : Model) (pos : Nat) : Bool :=
  let T := timeY rom mo pos
  ms.all fun (φ, t) =>
    let (c, n) := aim T φ EARLY
    match runT (zeros n) (trStart rom mo pos c) with
    | some r => flags.contains r.bus.s.ifl && sameBut r (withIf t r.bus.s.ifl) (4 * (T.toUInt16 - T0.toUInt16))
    | none => false

def startsOk (rom : ByteArray) (φs : List Nat) (mo : Model) (lo n : Nat) : Bool :=
  let T0 := timeY rom mo 0
  let ms := φs.map fun φ => (φ, mid rom mo φ)
  (List.range n).all fun i => startOk rom T0 ms mo (lo + i)

theorem aim_lt (T φ e : Nat) : (aim T φ e).1 < 17556 := Nat.mod_lt _ (by decide)

theorem startsOk_sound {rom φs mo lo n} (h : startsOk rom φs mo lo n = true) (pos : Nat) (h1 : lo ≤ pos) (h2 : pos < lo + n) :
    ∃ e : UInt16, ∀ φ ∈ φs, ∃ c, c < 17556 ∧ ∃ v ∈ flags,
      Reach (trStart rom mo pos c) (withIf (mid rom mo φ) v) (4 * e) := by
  unfold startsOk at h
  have h := List.all_eq_true.mp h (pos - lo) (List.mem_range.mpr (by omega))
  rw [show lo + (pos - lo) = pos by omega] at h
  refine ⟨(timeY rom mo pos).toUInt16 - (timeY rom mo 0).toUInt16, fun φ hφ => ?_⟩
  have h := List.all_eq_true.mp h (φ, mid rom mo φ) (List.mem_map.mpr ⟨φ, hφ, rfl⟩)
  dsimp only at h
  split at h
  · rename_i r hr
    rw [Bool.and_eq_true] at h
    exact ⟨_, aim_lt _ _ _, _, List.contains_iff_mem.mp h.1, reach_run hr h.2⟩
  · cases h

/-! ### Check 2: both early states reach the canonical state -/

def midOk (rom : ByteArray) (mo : Model) (φ : Nat) : Bool :=
  flags.all fun v =>
    match runT (zeros (LATE - EARLY)) (withIf (mid rom mo φ) v) with
    | some r => sameBut r (node rom φ) 0
    | none => false

theorem midOk_sound {rom mo φ} (h : midOk rom mo φ = true) : ∀ v ∈ flags, Reach (withIf (mid rom mo φ) v) (node rom φ) 0 := by
  intro v hv
  have h := List.all_eq_true.mp h v hv
  split at h
  · rename_i r hr; exact reach_run hr h
  · cases h

/-! ### Check 3: the resets -/

/-- wait until input moment `n`, press the four buttons for one frame, wait `q`
frames: from the canonical state of phase `src` to that of phase `dst` -/
structure Edge where
  src : Nat
  n   : Nat
  q   : Nat
  dst : Nat
  d   : UInt16

def findNode (ns : List (Nat × Core Tr)) (φ : Nat) : Option (Core Tr) :=
  (ns.find? fun p => p.1 == φ).map (·.2)

def walk (ns : List (Nat × Core Tr)) (src : Nat) : List Edge → Nat → Core Tr → Bool
  | [], _, _ => true
  | e :: es, cur, w =>
    match runT (zeros (e.n - cur)) w with
    | none => false
    | some w =>
      match runT (0xF0 :: zeros e.q) w, findNode ns e.dst with
      | some r, some t => e.src == src && sameBut r t e.d && walk ns src es e.n w
      | _, _ => false

/-- all edges from one phase, in one walk -/
def rowOk (rom : ByteArray) (φs : List Nat) (src : Nat) (es : List Edge) : Bool :=
  walk (φs.map fun φ => (φ, node rom φ)) src es LATE (node rom src)

theorem findNode_sound {rom : ByteArray} {φs : List Nat} {φ : Nat} {t : Core Tr} (h : findNode (φs.map fun φ => (φ, node rom φ)) φ = some t) : t = node rom φ := by
  unfold findNode at h
  cases hf : (φs.map fun φ => (φ, node rom φ)).find? (fun p => p.1 == φ) with
  | none => rw [hf] at h; cases h
  | some p =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have h1 := List.find?_some hf
    obtain ⟨φ', _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf)
    simp only [beq_iff_eq] at h1
    subst h1; exact h.symm

theorem walk_sound {rom : ByteArray} {φs : List Nat} {src : Nat} : ∀ es cur w,
    walk (φs.map fun φ => (φ, node rom φ)) src es cur w = true → Reach (node rom src) w 0 →
    ∀ e ∈ es, e.src = src ∧ Reach (node rom e.src) (node rom e.dst) e.d := by
  intro es
  induction es with
  | nil => intro _ _ _ _ e he; cases he
  | cons a es ih =>
    intro cur w h r e he
    unfold walk at h
    split at h
    · cases h
    · rename_i w1 hw1
      split at h
      · rename_i r1 t hr1 ht
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        have r2 : Reach (node rom src) w1 0 := by
          have := r.trans (reach_run0 hw1); rwa [UInt16.add_zero] at this
        rcases List.mem_cons.mp he with rfl | he
        · refine ⟨h.1.1, ?_⟩
          have := findNode_sound ht; subst this
          have := r2.trans (reach_run hr1 h.1.2)
          rw [UInt16.zero_add] at this
          rw [h.1.1]; exact this
        · exact ih _ _ h.2 r2 e he
      · cases h

theorem reach_refl (t : Core Tr) : Reach t t 0 := by
  intro δ b r
  exact ⟨[], b, rfl, by rw [UInt16.add_zero]; exact r⟩

theorem rowOk_sound {rom : ByteArray} {φs : List Nat} {src : Nat} {es : List Edge} (h : rowOk rom φs src es = true) :
    ∀ e ∈ es, Reach (node rom e.src) (node rom e.dst) e.d := fun e he =>
  (walk_sound es _ _ h (reach_refl _) e he).2

end GB
