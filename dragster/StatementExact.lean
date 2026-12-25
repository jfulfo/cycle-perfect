import Statement
import CartridgeRuns.Result

/-!
# The bound is exact

The bound of `Statement.lean`, together with one whole race, run by the kernel from power-on to the finish branch,
that is legal and shows exactly 5.5778 s. So on this model 5.57 is the best legal time of the NTSC cartridge.
-/

open Dragster Atari Cartridge

theorem best_legal_dragster_is_557 :
    (∀ (s t : State) (p : Nat), PowerOn ntsc s → Reachable ntsc s t → LegalFinishAt t p → 55778 ≤ time t.ram p) ∧
    (∃ s t, PowerOn ntsc s ∧ Reachable ntsc s t ∧ LegalFinishAt t 0 ∧ time t.ram 0 = 55778) := by
  refine ⟨fun _ _ _ h0 h hf => (no_legal_finish_under_557 h0 h hf).2, ?_⟩
  obtain ⟨s, t, h0, h, hf, _, ht⟩ := Runs.legal_557_reached
  exact ⟨s, t, h0, h, hf, ht⟩

#print axioms best_legal_dragster_is_557
