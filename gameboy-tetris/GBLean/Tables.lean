/-
  The tables of resets and routes, read from text files, and the checks that run
  over them in pieces at the same time.

  The files are only hints. A wrong table can only make a check fail.
-/
import GBLean.AnyStart
import GBLean.Embed
namespace GB
open Replay

/-- the decimal numbers in a text -/
def nums (b : ByteArray) : Array Nat := Id.run do
  let mut r : Array Nat := #[]
  let mut cur := 0
  let mut on := false
  for i in [0:b.size] do
    let c := b.get! i
    if c ≥ 48 && c ≤ 57 then
      cur := cur * 10 + (c - 48).toNat
      on := true
    else if on then
      r := r.push cur
      cur := 0
      on := false
  if on then r := r.push cur
  return r

def edgesOf (b : ByteArray) : Array Edge :=
  let a := nums b
  Array.ofFn (n := a.size / 5) fun i => ⟨a[5 * i.val]!, a[5 * i.val + 1]!, a[5 * i.val + 2]!, a[5 * i.val + 3]!, a[5 * i.val + 4]!.toUInt16⟩
def coverOf (b : ByteArray) : Array (Nat × Nat) :=
  let a := nums b
  Array.ofFn (n := a.size / 2) fun i => (a[2 * i.val]!, a[2 * i.val + 1]!)

/-! ### In pieces -/

/-- its own copy of the ROM for every task (see `own` in Par.lean) -/
@[noinline] def ownRom (rom : ByteArray) : ByteArray := rom.extract 0 rom.size
theorem ownRom_eq (rom : ByteArray) : ownRom rom = rom := ByteArray.extract_zero_size

def pieceLen : Nat := 500
def startsPar (rom : ByteArray) (φs : List Nat) : Bool :=
  allPar ([Model.dmg0, .dmgABC, .mgb].flatMap fun mo =>
    (List.range 36).map fun j => fun _ => startsOk (ownRom rom) φs mo (j * pieceLen) pieceLen)

theorem startsPar_sound {rom : ByteArray} {φs : List Nat} (h : startsPar rom φs = true) (mo : Model) (pos : Nat) (hp : pos < 17556) :
    ∃ e : UInt16, ∀ φ ∈ φs, ∃ c, c < 17556 ∧ ∃ v ∈ flags,
      Reach (trStart rom mo pos c) (withIf (mid rom mo φ) v) (4 * e) := by
  unfold startsPar at h
  simp only [ownRom_eq] at h
  rw [allPar_eq, List.all_eq_true] at h
  have := h (fun _ => startsOk rom φs mo (pos / pieceLen * pieceLen) pieceLen) (List.mem_flatMap.mpr
    ⟨mo, by cases mo <;> simp, List.mem_map.mpr ⟨pos / pieceLen, List.mem_range.mpr (by unfold pieceLen; omega), rfl⟩⟩)
  exact startsOk_sound this pos (by unfold pieceLen; omega) (by unfold pieceLen; omega)

def midsPar (rom : ByteArray) (φs : List Nat) : Bool := [Model.dmg0, .dmgABC, .mgb].all fun mo => φs.all (midOk rom mo)

def edgesPar (rom : ByteArray) (φs : List Nat) (es : Array Edge) : Bool :=
  (es.all fun e => φs.contains e.src) &&
  allPar (φs.map fun φ => fun _ => rowOk (ownRom rom) φs φ (es.toList.filter fun e => e.src == φ))

theorem edgesPar_sound {rom : ByteArray} {φs : List Nat} {es : Array Edge} (h : edgesPar rom φs es = true) :
    ∀ e ∈ es, Reach (node rom e.src) (node rom e.dst) e.d := by
  unfold edgesPar at h
  simp only [ownRom_eq] at h
  rw [allPar_eq, Bool.and_eq_true, List.all_eq_true] at h
  intro e he
  have h1 : e.src ∈ φs := by
    have := Array.all_eq_true'.mp h.1 e he
    simpa using this
  have := h.2 _ (List.mem_map.mpr ⟨e.src, h1, rfl⟩)
  exact rowOk_sound this e (List.mem_filter.mpr ⟨by simpa using he, by simp⟩)

/-- the difference of the dividers where we join the movie (a hint) -/
def shiftOf (rom : ByteArray) (mv : Movie) (tgt : Nat) : UInt16 := (node rom tgt).bus.s.div - (joined rom mv).bus.s.div

/-- **The checks give the routes.** `φs`: the phases of the first wait; `ψs`: all phases. -/
def mkRoutes {rom : ByteArray} {mv : Movie} {φs ψs : List Nat} {es : Array Edge} {cover : Array (Nat × Nat)} {tgt : Nat} {d : UInt16}
    (h1 : startsPar rom φs = true) (h2 : midsPar rom φs = true) (h3 : edgesPar rom ψs es = true)
    (h4 : coverOk φs es cover tgt d = true) (h5 : sameBut (node rom tgt) (joined rom mv) d = true) : Routes rom mv where
  phases := φs
  edges := es
  cover := cover
  target := tgt
  shift := d
  starts mo pos hp := by
    obtain ⟨e, he⟩ := startsPar_sound h1 mo pos hp
    refine ⟨e, fun φ hφ => ?_⟩
    obtain ⟨c, hc, v, hv, r⟩ := he φ hφ
    have r2 := midOk_sound (List.all_eq_true.mp (List.all_eq_true.mp h2 mo (by cases mo <;> simp)) φ hφ) v hv
    have r3 := r.trans r2
    rw [UInt16.add_zero] at r3
    exact ⟨c, hc, r3⟩
  resets := edgesPar_sound h3
  all := h4
  join := h5

end GB
