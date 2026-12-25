import CartridgeRuns.BestA
import CartridgeRuns.BestB
import CartridgeRuns.BestC
import CartridgeRuns.BestD
import CartridgeRuns.FalseA
import CartridgeRuns.FalseB
import CartridgeRuns.FalseC
import Cartridge.Main

/-!
# What does happen when the NTSC cartridge runs on the console model

Two whole races, from power-on to the finish branch, run instruction by instruction by the kernel: the
theorem of `Cartridge/Main.lean` is not empty and its bound is exact, and a false start does cross the line
in less than 5.57 s.
-/

namespace Dragster.Runs
open Mos Atari Fast Cartridge

theorem start_powerOn : PowerOn ntsc (state start 0) := by
  refine ⟨⟨by decide, by decide, by decide, by decide, fun i => cellOf_lt _ _⟩, ?_⟩
  have : romByte ntsc 0x7FC + 256 * romByte ntsc 0x7FD = 0xF000 := by decide +kernel
  exact this.symm

/-- **5.57 is possible** for the NTSC cartridge on the model: a legal finish (neither EARLY nor BLOWN) with exactly 5.5778 s on the clock. -/
theorem legal_557_reached : ∃ s t, PowerOn ntsc s ∧ Reachable ntsc s t ∧ LegalFinishAt t 0 ∧
    ClockValid t.ram 0 ∧ time t.ram 0 = 55778 :=
  ⟨_, _, start_powerOn, (((bestA.trans bestB).trans bestC).trans bestD) start_powerOn.1,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by unfold ClockValid; decide +kernel, by decide +kernel⟩

/-- **A false start does cross the line in less than 5.57 s** on the model: 3.3734 s, with the picture EARLY
(`$D4` = 29).  The other player's clock shows 3.3400 at that moment, and `$8F` holds 0, the player's number. -/
theorem false_start_reached : ∃ s t, PowerOn ntsc s ∧ Reachable ntsc s t ∧
    t.cpu.pc = 0xF39E ∧ t.cpu.z = false ∧ t.cpu.x = 0 ∧ t.ram 84 = 29 ∧ time t.ram 0 = 33734 ∧
    t.ram 15 = 0 ∧ t.ram 52 = 0x03 ∧ t.ram 54 = 0x34 ∧ t.ram 56 = 0x00 :=
  ⟨_, _, start_powerOn, ((falseA.trans falseB).trans falseC) start_powerOn.1,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ### The statement of the 2022 Coq project `finegeometer/coq-atari-emulator`

`Claim.v` there says: whenever the branch at `$F39E` is about to be taken, the active player's clock is a
valid decimal number of at least 5.5700.  This is earlier work on the same question; its README says "Proof not
included".  The statement does not exclude false starts, and as written it reads the other player's clock with
the digit pairs reversed.  Below are our transcriptions of it, over *our* model.  The Coq project was not run. -/

/-- Its shape: from any state with the program counter at `$F000`. -/
def Claim (clock : State → Option Nat) : Prop := ∀ s t, s.Bytes → s.cpu.pc = 0xF000 → Reachable ntsc s t →
  t.cpu.pc = 0xF39E → t.cpu.z = false → ∃ v, clock t = some v ∧ 55700 ≤ v

def decimal (a b c : Nat) : Option Nat :=
  if isBcd a ∧ isBcd b ∧ isBcd c then some (digits a * 10000 + digits b * 100 + digits c) else none

/-- The clock as `timer_100μs` literally computes it: `concat` puts its first argument in the low bits, so
`$B3` gives the last two digits, and it reads `$B3, $B5, $B7` if bit 0 of `$8F` is 1, else `$B4, $B6, $B8`. -/
def clockAsWritten (t : State) : Option Nat :=
  if t.ram 15 % 2 = 1 then decimal (t.ram 55) (t.ram 53) (t.ram 51) else decimal (t.ram 56) (t.ram 54) (t.ram 52)

/-- The clock as its comments describe it: the active player's own, most significant byte first. -/
def clockAsMeant (t : State) : Option Nat :=
  if t.ram 15 % 2 = 0 then decimal (t.ram 51) (t.ram 53) (t.ram 55) else decimal (t.ram 52) (t.ram 54) (t.ram 56)

/-- In our transcription of the formula as written, the clock at the false start's finish is "0.3403". -/
theorem claim_as_written_false : ¬ Claim clockAsWritten := by
  obtain ⟨s, t, hs, h, hpc, hz, _, _, _, h15, h52, h54, h56⟩ := false_start_reached
  intro hc
  obtain ⟨v, hv, hge⟩ := hc s t hs.1 (hs.2.trans (by decide +kernel)) h hpc hz
  unfold clockAsWritten at hv
  rw [h15, h52, h54, h56] at hv
  have : decimal 0 52 3 = some 3403 := by decide
  rw [ite_eq_right (by decide)] at hv
  have hv := this.symm.trans hv
  cases hv
  omega

/-- Our transcription of the intended reading is false in our model too, because of false starts. -/
theorem claim_as_meant_false : ¬ Claim clockAsMeant := by
  obtain ⟨s, t, hs, h, hpc, hz, _, _, ht, h15, _⟩ := false_start_reached
  intro hc
  obtain ⟨v, hv, hge⟩ := hc s t hs.1 (hs.2.trans (by decide +kernel)) h hpc hz
  unfold clockAsMeant at hv
  rw [h15, ite_eq_left (by decide)] at hv
  unfold decimal at hv
  split at hv
  · cases hv
    unfold time at ht
    simp only [Nat.add_zero] at ht
    omega
  · cases hv

end Dragster.Runs
