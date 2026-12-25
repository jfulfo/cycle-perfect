import Dragster.Main
import Cartridge.Pieces

/-!
# What the RAM means in terms of the written rules

`Lane ram p f c`: player `p`'s RAM cells either show a legal, still running race of `Dragster.run` whose
next step sees frame counter `f` and countdown `c`, or that player is out (finished, EARLY, BLOWN, or the
program is idle).  `World ram` says this for both players at the top of the main loop.
-/

namespace Dragster.Cartridge
open Dragster Sym Mos Atari

/-! ### The clock in decimal digits -/

def isBcd (b : Nat) : Prop := b / 16 < 10 ∧ b % 16 < 10
def digits (b : Nat) : Nat := b / 16 * 10 + b % 16

instance (b : Nat) : Decidable (isBcd b) := inferInstanceAs (Decidable (_ ∧ _))

/-- Player `p`'s game clock in units of 0.0001 s: cells `$B3`, `$B5`, `$B7` (`$B4`, `$B6`, `$B8`). -/
def time (ram : Nat → Nat) (p : Nat) : Nat :=
  digits (ram (51 + p)) * 10000 + digits (ram (53 + p)) * 100 + digits (ram (55 + p))

def ClockValid (ram : Nat → Nat) (p : Nat) : Prop :=
  isBcd (ram (51 + p)) ∧ isBcd (ram (53 + p)) ∧ isBcd (ram (55 + p))

theorem dadd_digits : ∀ a, a < 256 → isBcd a → ∀ b, b ∈ [0x34, 0x03, 0x00] → ∀ c, c < 2 →
    isBcd (daddVal a b c) ∧
    digits (daddVal a b c) + 100 * (daddCarry a b c).toNat = digits a + digits b + c := by
  decide +kernel

theorem toNat_lt (b : Bool) : b.toNat < 2 := by cases b <;> decide

/-! ### Lanes -/

/-- The clock cells show `n` ticks (or the countdown is still running and there are none yet). -/
def ClockIs (ram : Nat → Nat) (p n : Nat) : Prop :=
  (ram 13 ≠ 0 ∧ n = 0) ∨ (ram 13 = 0 ∧ ClockValid ram p ∧ time ram p = n * tick)

structure Shows (ram : Nat → Nat) (p : Nat) (r : Race) : Prop where
  racing : r.status = .racing
  early : r.early = false
  gear : r.car.gear ≤ 4
  rpm : ram (40 + p) = r.car.rpm
  cc : ram (76 + p) = r.car.gear + 128 * r.car.clutch.toNat
  held : ram (86 + p) = bif r.car.held then 0 else 4
  speed : ram (64 + p) = r.car.speed
  dist : ram (58 + p) * 256 + ram (66 + p) = r.dist
  pos : ram (58 + p) ≤ 96
  clock : ClockIs ram p r.clock
  notBlown : ram (78 + p) = 0
  notDone : ram (82 + p) = 0
  noPicture : ram (84 + p) = 0

def Live (ram : Nat → Nat) (p f c : Nat) : Prop :=
  ∃ (S : Start) (inputs : Nat → Input) (k : Nat),
    S.frameAt k = f ∧ S.countdownAt k = c ∧ Shows ram p (Dragster.run S inputs k)

/-- Finished, or the picture EARLY or BLOWN is shown, or the program is idle. -/
def Out (ram : Nat → Nat) (p : Nat) : Prop := ram (82 + p) ≠ 0 ∨ ram (84 + p) ≠ 0 ∨ 128 ≤ ram 57

/-- What the clock shows once the player is marked as finished (`$D2`) without the picture EARLY or BLOWN
(`$D4`): either it has been blanked (after power-on or Select), or a legal time of at least 5.5778 s. -/
def Final (ram : Nat → Nat) (p : Nat) : Prop := ram (82 + p) ≠ 0 → ram (84 + p) = 0 →
  ram 13 = 0 ∧ (ram (51 + p) = 0xAA ∨ ClockValid ram p ∧ 55778 ≤ time ram p)

structure Lane (ram : Nat → Nat) (p f c : Nat) : Prop where
  rpm : ram (40 + p) < 32
  cc : ram (82 + p) = 0 → ram (76 + p) ∈ gearCells
  state : Out ram p ∨ Live ram p f c
  final : Final ram p

def laneCells (p : Nat) : List Nat :=
  [40 + p, 51 + p, 53 + p, 55 + p, 58 + p, 64 + p, 66 + p, 76 + p, 78 + p, 82 + p, 84 + p, 86 + p]

theorem Lane.congr {ρ σ : Nat → Nat} {p f c : Nat} (h : Lane ρ p f c)
    (hc : ∀ i, i ∈ laneCells p → σ i = ρ i) (h13 : σ 13 = ρ 13) (h57 : 128 ≤ ρ 57 → 128 ≤ σ 57) :
    Lane σ p f c := by
  simp only [laneCells, List.forall_mem_cons, List.forall_mem_nil, and_true] at hc
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, _⟩ := hc
  refine ⟨by rw [c1]; exact h.rpm, by rw [c10, c8]; exact h.cc, ?_, by
    have hk := h.final
    unfold Final ClockValid time at hk ⊢
    rw [h13, c2, c3, c4, c10, c11]; exact hk⟩
  rcases h.state with ho | ⟨S, inputs, k, hf, hcd, hs⟩
  · left
    unfold Out at ho ⊢
    rw [c10, c11]
    rcases ho with ho | ho | ho
    · exact .inl ho
    · exact .inr (.inl ho)
    · exact .inr (.inr (h57 ho))
  · right
    refine ⟨S, inputs, k, hf, hcd, ?_⟩
    have hk := hs.clock
    refine ⟨hs.racing, hs.early, hs.gear, by rw [c1]; exact hs.rpm, by rw [c8]; exact hs.cc,
      by rw [c12]; exact hs.held, by rw [c6]; exact hs.speed, by rw [c5, c7]; exact hs.dist,
      by rw [c5]; exact hs.pos, ?_, by rw [c9]; exact hs.notBlown, by rw [c10]; exact hs.notDone,
      by rw [c11]; exact hs.noPicture⟩
    unfold ClockIs ClockValid time at hk ⊢
    rw [h13, c2, c3, c4]; exact hk

/-- The countdown goes from `c` to `c - 1`; when it reaches 0 the clocks are set to 0. -/
theorem Lane.count {ρ σ : Nat → Nat} {p f c : Nat} (h : Lane ρ p f c)
    (hc : ∀ i, i ∈ [40 + p, 58 + p, 64 + p, 66 + p, 76 + p, 78 + p, 82 + p, 84 + p, 86 + p] → σ i = ρ i)
    (h13 : ρ 13 ≠ 0) (h57 : σ 57 = ρ 57)
    (hz : σ 13 ≠ 0 ∨ (σ 13 = 0 ∧ σ (51 + p) = 0 ∧ σ (53 + p) = 0 ∧ σ (55 + p) = 0)) : Lane σ p f c := by
  simp only [List.forall_mem_cons, List.forall_mem_nil, and_true] at hc
  obtain ⟨c1, c5, c6, c7, c8, c9, c10, c11, c12, _⟩ := hc
  refine ⟨by rw [c1]; exact h.rpm, by rw [c10, c8]; exact h.cc, ?_, by
    unfold Final
    rw [c10, c11]; exact fun a b => absurd (h.final a b).1 h13⟩
  rcases h.state with ho | ⟨S, inputs, k, hf, hcd, hs⟩
  · left
    unfold Out at ho ⊢
    rw [c10, c11, h57]; exact ho
  · right
    refine ⟨S, inputs, k, hf, hcd, ?_⟩
    have h0 : (Dragster.run S inputs k).clock = 0 := by
      rcases hs.clock with hk | hk
      · exact hk.2
      · exact absurd hk.1 h13
    refine ⟨hs.racing, hs.early, hs.gear, by rw [c1]; exact hs.rpm, by rw [c8]; exact hs.cc,
      by rw [c12]; exact hs.held, by rw [c6]; exact hs.speed, by rw [c5, c7]; exact hs.dist,
      by rw [c5]; exact hs.pos, ?_, by rw [c9]; exact hs.notBlown, by rw [c10]; exact hs.notDone,
      by rw [c11]; exact hs.noPicture⟩
    rw [h0]
    rcases hz with hz | ⟨hz, z1, z2, z3⟩
    · exact .inl ⟨hz, rfl⟩
    · refine .inr ⟨hz, ?_, ?_⟩
      · unfold ClockValid; rw [z1, z2, z3]; decide
      · unfold time; rw [z1, z2, z3]; decide

/-- Right after Reset both players start a new race, with whatever RPM the engine had. -/
theorem Lane.fresh {ρ : Nat → Nat} {p f c : Nat} (hf : f < 256) (hr : ρ (40 + p) < 32) (h13 : ρ 13 ≠ 0)
    (hz : ∀ i, i ∈ [58 + p, 64 + p, 66 + p, 76 + p, 78 + p, 82 + p, 84 + p] → ρ i = 0)
    (h6 : ρ (86 + p) = 4) : Lane ρ p f c := by
  simp only [List.forall_mem_cons, List.forall_mem_nil, and_true] at hz
  obtain ⟨c5, c6, c7, c8, c9, c10, c11, _⟩ := hz
  refine ⟨hr, fun _ => by rw [c8]; decide, .inr ⟨⟨f, c, ⟨ρ (40 + p), hr⟩⟩, fun _ => ⟨false, false⟩, 0, ?_, rfl, ?_⟩,
    fun h => absurd c10 h⟩
  · unfold Start.frameAt; simp only; omega
  · refine ⟨rfl, rfl, Nat.zero_le _, rfl, c8, h6, c6, ?_, by rw [c5]; decide, .inl ⟨h13, rfl⟩, c9, c10, c11⟩
    rw [c5, c7]; rfl

/-- A player who has finished. -/
theorem Lane.done {ρ : Nat → Nat} {p f c : Nat} (hr : ρ (40 + p) < 32) (h2 : ρ (82 + p) ≠ 0) (h : Final ρ p) :
    Lane ρ p f c :=
  ⟨hr, fun h => absurd h h2, .inl (.inl h2), h⟩

/-- `o` players are served in turn: `Turn ram p d` says that player `p`'s next step is `d` frames from now
and the other player's `d + 1` frames from now.  "Now" is the frame counter `$81` and the countdown `$8D`. -/
def Turn (ram : Nat → Nat) (p d : Nat) : Prop :=
  (ram 1 + d) % 2 = 1 - p ∧
  Lane ram p ((ram 1 + d) % 256) (ram 13 - d) ∧
  Lane ram (1 - p) ((ram 1 + (d + 1)) % 256) (ram 13 - (d + 1))

/-- The invariant at the top of the main loop, and all through the picture drawing. -/
def World (ram : Nat → Nat) : Prop := ∃ p, p < 2 ∧ Turn ram p 1

theorem two {p : Nat} (hp : p < 2) : p = 0 ∨ p = 1 := by omega

theorem World.congr {ρ σ : Nat → Nat} (h : World ρ) (ha : Agree keep ρ σ) : World σ := by
  obtain ⟨p, hp, h1, h2, h3⟩ := h
  have e1 := ha 1 (by decide)
  have e13 := ha 13 (by decide)
  have e57 := ha 57 (by decide)
  refine ⟨p, hp, by rw [e1]; exact h1, ?_, ?_⟩
  · rw [e1, e13]
    refine h2.congr (fun i hi => ha i ?_) e13 (by rw [e57]; exact id)
    rcases two hp with rfl | rfl <;> revert i <;> decide
  · rw [e1, e13]
    refine h3.congr (fun i hi => ha i ?_) e13 (by rw [e57]; exact id)
    rcases two hp with rfl | rfl <;> revert i <;> decide

end Dragster.Cartridge
