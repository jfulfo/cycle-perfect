import Dragster.Bridge
import Dragster.Replays
import Dragster.Cert.P0
import Dragster.Cert.P1
import Dragster.Cert.P2
import Dragster.Cert.P3
import Dragster.Cert.P4
import Dragster.Cert.P5
import Dragster.Cert.P6
import Dragster.Cert.P7
import Dragster.Cert.Q4
import Dragster.Cert.Q5

/-!
# 5.57 is the fastest legal time, under the written rules

Everything here is about `Dragster.run` from `Dragster/Rules.lean`, that is, about the *written* rules.
It is not a statement about the cartridge.
-/

namespace Dragster

theorem noFinish_166 : ∀ ph, ph < 8 → NoFinishWithin ph 166
  | 0, _ => Cert.P0.noFinish
  | 1, _ => Cert.P1.noFinish
  | 2, _ => Cert.P2.noFinish
  | 3, _ => Cert.P3.noFinish
  | 4, _ => Cert.P4.noFinish
  | 5, _ => Cert.P5.noFinish
  | 6, _ => Cert.P6.noFinish
  | 7, _ => Cert.P7.noFinish
  | n + 8, h => absurd h (by omega)

/-- **The lower bound.**  Whatever the frame counter and the countdown were at the start, and whatever
the player does, a run that finishes without ever being EARLY or BLOWN has at least 167 timed steps. -/
theorem legal_finish_needs_167 (s : Start) (inputs : Nat → Input) (n : Nat)
    (h : LegalFinish s inputs n) : 167 ≤ (run s inputs n).clock :=
  clock_gt_of_noFinish (noFinish_166 _ (Nat.mod_lt _ (by omega))) h

/-- With the frame counter at 10 or 12 at player 0's first step, 168 timed steps are needed. -/
theorem legal_finish_needs_168 (f cd : Nat) (rpm : Fin 32) (hf : f = 10 ∨ f = 12) (hc : cd = 157 ∨ cd = 158)
    (inputs : Nat → Input) (n : Nat) (h : LegalFinish ⟨f, cd, rpm⟩ inputs n) :
    168 ≤ (run ⟨f, cd, rpm⟩ inputs n).clock := by
  refine clock_gt_of_noFinish ?_ h
  rcases hf with rfl | rfl <;> rcases hc with rfl | rfl
  all_goals simp only [Start.phaseAt, Start.frameAt, Start.clockStart]
  · exact Cert.Q4.noFinish
  · exact Cert.Q4.noFinish
  · exact Cert.Q5.noFinish
  · exact Cert.Q5.noFinish

/-- `t` is the smallest number of timed steps of any legal finish from start `s`. -/
def FastestLegal (s : Start) (t : Nat) : Prop :=
  (∃ inputs n, LegalFinish s inputs n ∧ (run s inputs n).clock = t) ∧
  ∀ inputs n, LegalFinish s inputs n → t ≤ (run s inputs n).clock

theorem legal_of_result {s : Start} {inputs : Nat → Input} {n t : Nat}
    (h : (run s inputs n).result = (.finished, false, t)) :
    LegalFinish s inputs n ∧ (run s inputs n).clock = t := by
  simp only [Race.result, Prod.mk.injEq] at h
  exact ⟨(legalFinish_iff ..).mpr ⟨h.1, h.2.1⟩, h.2.2⟩

/-- **The exact minimum**, for every frame counter, both countdown offsets and any leftover RPM: 167
timed steps for six of the eight phases, 168 for the other two. -/
theorem fastest_legal (f cd : Nat) (rpm : Fin 32) (hc : cd ∈ [157, 158]) :
    FastestLegal ⟨f, cd, rpm⟩ (if f / 2 % 8 = 5 ∨ f / 2 % 8 = 6 then 168 else 167) := by
  -- it is enough to look at the even frame counters 0 to 14
  have hrun : ∀ inputs n, run ⟨f, cd, rpm⟩ inputs n = run ⟨2 * (f / 2 % 8), cd, rpm⟩ inputs n :=
    fun inputs n => run_congr_frame (by omega) cd rpm inputs n
  unfold FastestLegal LegalFinish
  simp only [hrun]
  have hp : f / 2 % 8 < 8 := Nat.mod_lt _ (by omega)
  generalize f / 2 % 8 = p at hp
  show FastestLegal ⟨2 * p, cd, rpm⟩ _
  constructor
  · match p, hp with
    | 0, _ => exact ⟨_, _, legal_of_result (best0_result cd hc rpm)⟩
    | 1, _ => exact ⟨_, _, legal_of_result (best2_result cd hc rpm)⟩
    | 2, _ => exact ⟨_, _, legal_of_result (best4_result cd hc rpm)⟩
    | 3, _ => exact ⟨_, _, legal_of_result (best6_result cd hc rpm)⟩
    | 4, _ => exact ⟨_, _, legal_of_result (best8_result cd hc rpm)⟩
    | 5, _ => exact ⟨_, _, legal_of_result (best10_result cd hc rpm)⟩
    | 6, _ => exact ⟨_, _, legal_of_result (best12_result cd hc rpm)⟩
    | 7, _ => exact ⟨_, _, legal_of_result (best14_result cd hc rpm)⟩
    | n + 8, h => omega
  · intro inputs n h
    split
    · exact legal_finish_needs_168 (2 * p) cd rpm (by omega) (by simpa using hc) inputs n h
    · exact legal_finish_needs_167 _ inputs n h

/-- **Displayed time, impossible side.**  Every legal finish shows at least 5.57, so never 5.51 or
5.54. -/
theorem displayed_time_at_least_557 (s : Start) (inputs : Nat → Input) (n : Nat)
    (h : LegalFinish s inputs n) :
    557 ≤ displayedHundredths (run s inputs n).clock ∧
    displayedHundredths (run s inputs n).clock ≠ 551 ∧
    displayedHundredths (run s inputs n).clock ≠ 554 := by
  have := legal_finish_needs_167 s inputs n h
  unfold displayedHundredths tick
  omega

/-- The display has four digits.  The clock of a finished run never overflowed, so what is shown really
is `displayedHundredths`, and is at most 99.99. -/
theorem displayed_time_fits (s : Start) (inputs : Nat → Input) (n : Nat)
    (h : LegalFinish s inputs n) : displayedHundredths (run s inputs n).clock ≤ 9999 := by
  have := clock_lt s inputs n (by rw [h.1]; decide)
  unfold clockLimit at this
  unfold displayedHundredths
  omega

/-- **Displayed time, possible side.**  5.57 is reached, by an explicit list of inputs. -/
theorem displayed_time_557_possible :
    LegalFinish ⟨0, 158, 0⟩ (play best0) 246 ∧
    displayedHundredths (run ⟨0, 158, 0⟩ (play best0) 246).clock = 557 := by
  have h := legal_of_result (best0_result 158 (by decide) 0)
  exact ⟨h.1, by rw [h.2]; rfl⟩

/-- 5.51, 5.54 and 5.57 are the displays for 165, 166 and 167 timed steps. -/
theorem displays : displayedHundredths 165 = 551 ∧ displayedHundredths 166 = 554 ∧
    displayedHundredths 167 = 557 ∧ displayedHundredths 168 = 561 := by decide

/-- **Why legality matters.**  A false start, which the game marks EARLY, crosses the line after only
90 timed steps (3.00 s). -/
theorem false_start_finishes_in_90 :
    (run ⟨0, 158, 0⟩ (play falseStart) 169).status = .finished ∧
    (run ⟨0, 158, 0⟩ (play falseStart) 169).early = true ∧
    (run ⟨0, 158, 0⟩ (play falseStart) 169).clock = 90 ∧ displayedHundredths 90 = 300 := by
  have h := falseStart_result 158 (by decide)
  simp only [Race.result, Prod.mk.injEq] at h
  exact ⟨h.1, h.2.1, h.2.2, rfl⟩

end Dragster
