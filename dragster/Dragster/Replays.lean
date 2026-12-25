import Dragster.Bridge

/-!
# Explicit input sequences

Found by `tools/gen_best.py`; here they are only replayed.  `(4, gas)` means: hold just the fire
button for 4 steps.  Every list starts at player 0's first step after Reset, 79 steps before the
clock starts.
-/

namespace Dragster

def idle : Input := ⟨false, false⟩
def gas : Input := ⟨true, false⟩
def clutch : Input := ⟨false, true⟩
def both : Input := ⟨true, true⟩

/-- Play a list of held inputs; afterwards let go of everything. -/
def play : List (Nat × Input) → Nat → Input
  | [], _ => idle
  | (n, i) :: rest, k => if k < n then i else play rest (k - n)

/-- Frame counter 0 at the start: finishes at step 246 with 167 timed steps. -/
def best0 : List (Nat × Input) :=
  [(74, idle), (4, gas), (1, both), (1, gas), (1, idle), (14, gas), (1, both), (6, idle), (1, gas), (1, idle), (1, gas), (1, idle), (1, gas), (1, idle), (1, gas), (1, clutch), (1, gas), (1, idle), (1, gas), (3, idle), (1, gas), (3, idle), (1, gas), (3, idle), (1, gas), (3, idle), (1, gas), (3, idle), (1, gas), (1, idle), (1, clutch), (2, gas), (7, idle), (1, gas), (7, idle), (1, gas), (7, idle), (1, gas), (4, idle), (1, clutch), (1, gas), (1, idle), (1, gas), (5, idle), (1, clutch), (2, gas), (7, idle), (1, gas), (2, idle), (1, clutch), (1, gas), (3, idle), (1, gas), (3, idle), (1, clutch), (1, gas), (3, idle), (1, clutch), (1, gas), (5, idle), (1, gas), (6, idle), (1, clutch), (1, idle), (1, clutch), (1, gas), (2, clutch), (1, both), (9, clutch), (1, idle), (1, gas), (13, idle)]

/-- Frame counter 2 at the start: finishes at step 246 with 167 timed steps. -/
def best2 : List (Nat × Input) :=
  [(74, idle), (4, gas), (1, both), (1, gas), (1, idle), (14, gas), (1, both), (3, idle), (1, gas), (1, idle), (1, gas), (1, idle), (1, gas), (1, idle), (1, gas), (1, idle), (1, gas), (1, idle), (1, gas), (1, idle), (1, gas), (1, clutch), (6, idle), (1, gas), (3, idle), (1, gas), (3, idle), (1, gas), (3, idle), (1, gas), (1, clutch), (1, gas), (9, idle), (1, gas), (7, idle), (1, gas), (2, idle), (1, clutch), (1, gas), (3, idle), (1, gas), (5, idle), (1, clutch), (2, gas), (7, idle), (1, gas), (2, idle), (1, clutch), (1, gas), (3, idle), (1, gas), (3, idle), (1, clutch), (1, gas), (2, idle), (1, gas), (4, idle), (1, clutch), (1, gas), (1, idle), (1, gas), (7, idle), (1, gas), (2, idle), (1, clutch), (1, idle), (1, clutch), (1, gas), (1, idle), (1, gas), (2, idle), (2, clutch), (1, both), (1, clutch), (1, both), (1, clutch), (1, both), (1, clutch), (1, both), (2, clutch), (2, both), (1, clutch), (1, both), (1, clutch), (1, both), (1, clutch), (1, both), (1, clutch), (1, both), (1, clutch), (1, both), (1, clutch), (1, gas), (3, idle)]

/-- Frame counter 4 at the start: finishes at step 246 with 167 timed steps. -/
def best4 : List (Nat × Input) :=
  [(74, idle), (4, gas), (1, both), (1, gas), (1, idle), (14, gas), (1, both), (2, idle), (1, gas), (3, idle), (1, gas), (1, idle), (1, gas), (1, idle), (1, gas), (1, idle), (1, gas), (1, idle), (1, gas), (1, idle), (1, both), (5, idle), (1, gas), (3, idle), (1, gas), (3, idle), (1, gas), (3, idle), (1, gas), (1, idle), (1, clutch), (1, gas), (8, idle), (1, gas), (7, idle), (1, gas), (3, idle), (1, clutch), (1, gas), (2, idle), (1, gas), (1, clutch), (1, gas), (5, idle), (1, gas), (3, idle), (1, clutch), (1, gas), (2, idle), (1, gas), (4, idle), (1, clutch), (1, gas), (1, idle), (1, gas), (5, idle), (1, clutch), (2, gas), (7, idle), (1, gas), (2, idle), (1, clutch), (1, gas), (3, idle), (1, gas), (7, idle), (1, gas), (2, idle), (1, clutch), (1, idle), (1, clutch), (1, gas), (2, clutch), (1, both), (11, clutch), (5, both), (1, gas), (5, idle)]

/-- Frame counter 6 at the start: finishes at step 246 with 167 timed steps. -/
def best6 : List (Nat × Input) :=
  [(74, idle), (4, gas), (1, both), (1, gas), (1, idle), (14, gas), (1, both), (3, idle), (1, gas), (3, idle), (1, gas), (1, idle), (1, gas), (1, idle), (1, gas), (1, idle), (1, both), (1, gas), (2, idle), (1, gas), (3, idle), (1, gas), (3, idle), (1, gas), (3, idle), (1, gas), (3, idle), (1, gas), (3, idle), (1, gas), (1, clutch), (1, gas), (13, idle), (1, gas), (4, idle), (1, clutch), (1, gas), (3, idle), (1, clutch), (1, gas), (4, idle), (1, gas), (4, idle), (1, clutch), (1, gas), (1, idle), (1, gas), (5, idle), (1, clutch), (2, gas), (7, idle), (1, gas), (2, idle), (1, clutch), (1, gas), (3, idle), (1, gas), (3, idle), (1, clutch), (1, gas), (2, idle), (1, gas), (7, idle), (1, gas), (2, idle), (1, clutch), (1, idle), (1, clutch), (1, gas), (2, clutch), (1, both), (1, clutch), (1, both), (12, clutch), (9, idle)]

/-- Frame counter 8 at the start: finishes at step 246 with 167 timed steps. -/
def best8 : List (Nat × Input) :=
  [(74, idle), (4, gas), (1, both), (1, gas), (1, idle), (14, gas), (1, both), (6, idle), (1, gas), (1, idle), (1, gas), (1, idle), (1, gas), (1, idle), (1, gas), (1, clutch), (1, gas), (1, idle), (1, gas), (3, idle), (1, gas), (3, idle), (1, gas), (3, idle), (1, gas), (3, idle), (1, gas), (3, idle), (1, gas), (1, idle), (1, clutch), (1, gas), (12, idle), (1, gas), (7, idle), (1, gas), (2, idle), (1, clutch), (1, gas), (3, idle), (1, gas), (5, idle), (1, clutch), (2, gas), (7, idle), (1, gas), (2, idle), (1, clutch), (1, gas), (3, idle), (1, gas), (3, idle), (1, clutch), (1, gas), (2, idle), (1, gas), (4, idle), (1, clutch), (1, gas), (1, idle), (1, gas), (7, idle), (1, gas), (2, idle), (1, clutch), (1, idle), (1, clutch), (1, gas), (2, clutch), (1, both), (1, clutch), (1, both), (1, clutch), (1, both), (1, clutch), (1, both), (1, clutch), (1, both), (1, clutch), (1, both), (1, clutch), (1, both), (2, clutch), (8, idle), (1, gas), (1, idle)]

/-- Frame counter 10 at the start: finishes at step 247 with 168 timed steps. -/
def best10 : List (Nat × Input) :=
  [(74, idle), (4, gas), (1, both), (1, gas), (1, idle), (14, gas), (1, both), (3, idle), (1, gas), (1, idle), (1, gas), (1, idle), (1, gas), (1, idle), (1, gas), (1, idle), (1, gas), (1, idle), (1, gas), (1, idle), (1, gas), (1, clutch), (6, idle), (1, gas), (3, idle), (1, gas), (3, idle), (1, gas), (3, idle), (1, gas), (1, clutch), (6, idle), (1, gas), (7, idle), (1, gas), (2, idle), (1, clutch), (1, gas), (3, idle), (1, gas), (3, idle), (1, clutch), (1, gas), (2, idle), (1, gas), (2, idle), (1, clutch), (1, gas), (3, idle), (1, gas), (3, idle), (1, clutch), (1, gas), (2, idle), (1, gas), (4, idle), (1, clutch), (1, gas), (1, idle), (1, gas), (5, idle), (1, clutch), (2, gas), (6, idle), (1, clutch), (1, gas), (7, idle), (1, gas), (4, idle), (1, clutch), (1, idle), (1, clutch), (1, gas), (2, clutch), (1, both), (1, clutch), (1, gas), (22, idle)]

/-- Frame counter 12 at the start: finishes at step 247 with 168 timed steps. -/
def best12 : List (Nat × Input) :=
  [(74, idle), (4, gas), (1, both), (1, gas), (1, idle), (14, gas), (1, both), (2, idle), (1, gas), (3, idle), (1, gas), (1, idle), (1, gas), (1, idle), (1, gas), (1, idle), (1, gas), (1, idle), (1, gas), (1, idle), (1, both), (5, idle), (1, gas), (3, idle), (1, gas), (3, idle), (1, gas), (3, idle), (1, gas), (1, idle), (1, clutch), (5, idle), (1, gas), (7, idle), (1, gas), (3, idle), (1, clutch), (1, gas), (2, idle), (1, gas), (4, idle), (1, clutch), (1, gas), (5, idle), (1, clutch), (1, gas), (2, idle), (1, gas), (4, idle), (1, clutch), (1, gas), (1, idle), (1, gas), (5, idle), (1, clutch), (2, gas), (7, idle), (1, gas), (2, idle), (1, clutch), (1, gas), (3, idle), (1, clutch), (1, gas), (6, idle), (1, gas), (4, idle), (1, clutch), (1, idle), (1, clutch), (1, gas), (2, clutch), (1, both), (1, clutch), (1, both), (1, clutch), (1, both), (1, clutch), (1, both), (1, clutch), (1, both), (1, clutch), (1, gas), (15, idle)]

/-- Frame counter 14 at the start: finishes at step 246 with 167 timed steps. -/
def best14 : List (Nat × Input) :=
  [(74, idle), (4, gas), (1, both), (1, gas), (1, idle), (14, gas), (1, both), (3, idle), (1, gas), (3, idle), (1, gas), (1, idle), (1, gas), (1, idle), (1, gas), (1, idle), (1, both), (1, gas), (2, idle), (1, gas), (3, idle), (1, gas), (3, idle), (1, gas), (3, idle), (1, gas), (3, idle), (1, gas), (3, idle), (1, gas), (1, clutch), (1, gas), (1, idle), (1, gas), (7, idle), (1, gas), (7, idle), (1, gas), (4, idle), (1, clutch), (1, gas), (5, idle), (1, clutch), (1, gas), (2, idle), (1, gas), (4, idle), (1, clutch), (1, gas), (1, idle), (1, gas), (5, idle), (1, clutch), (2, gas), (7, idle), (1, gas), (2, idle), (1, clutch), (1, gas), (3, idle), (1, clutch), (1, gas), (6, idle), (1, gas), (4, idle), (1, clutch), (1, idle), (1, clutch), (1, gas), (13, clutch), (1, gas), (1, idle), (1, gas), (7, idle), (1, gas), (4, idle)]

/-- A false start: finishes at step 169 with 90 timed steps, but is marked EARLY. -/
def falseStart : List (Nat × Input) :=
  [(1, both), (7, gas), (1, both), (2, gas), (1, idle), (1, gas), (1, idle), (1, gas), (1, idle), (1, gas), (1, idle), (1, gas), (1, idle), (1, gas), (1, idle), (1, gas), (1, idle), (1, gas), (1, idle), (1, both), (1, gas), (8, idle), (1, gas), (3, idle), (1, gas), (3, idle), (1, gas), (1, idle), (1, clutch), (2, gas), (7, idle), (1, gas), (7, idle), (1, gas), (3, idle), (1, clutch), (1, gas), (2, idle), (1, gas), (4, idle), (1, clutch), (1, gas), (3, idle), (1, clutch), (1, gas), (4, idle), (1, gas), (4, idle), (1, clutch), (1, gas), (1, idle), (1, gas), (5, idle), (1, clutch), (2, gas), (7, idle), (1, gas), (2, idle), (1, clutch), (1, gas), (3, idle), (1, gas), (3, idle), (1, clutch), (1, gas), (2, idle), (1, gas), (7, idle), (1, gas), (2, idle), (1, clutch), (1, idle), (1, clutch), (1, gas), (3, clutch), (2, both), (1, clutch), (1, both), (1, clutch), (1, idle), (1, both), (1, clutch), (1, gas), (5, idle), (1, gas), (5, idle), (1, clutch), (1, gas), (1, idle)]

/-- A readable summary of where a race stands. -/
def Race.result (r : Race) : Status × Bool × Nat := (r.status, r.early, r.clock)

theorem best0_result : ∀ cd, cd ∈ [157, 158] → ∀ rpm,
    (run ⟨0, cd, rpm⟩ (play best0) 246).result = (.finished, false, 167) := by decide +kernel
theorem best2_result : ∀ cd, cd ∈ [157, 158] → ∀ rpm,
    (run ⟨2, cd, rpm⟩ (play best2) 246).result = (.finished, false, 167) := by decide +kernel
theorem best4_result : ∀ cd, cd ∈ [157, 158] → ∀ rpm,
    (run ⟨4, cd, rpm⟩ (play best4) 246).result = (.finished, false, 167) := by decide +kernel
theorem best6_result : ∀ cd, cd ∈ [157, 158] → ∀ rpm,
    (run ⟨6, cd, rpm⟩ (play best6) 246).result = (.finished, false, 167) := by decide +kernel
theorem best8_result : ∀ cd, cd ∈ [157, 158] → ∀ rpm,
    (run ⟨8, cd, rpm⟩ (play best8) 246).result = (.finished, false, 167) := by decide +kernel
theorem best10_result : ∀ cd, cd ∈ [157, 158] → ∀ rpm,
    (run ⟨10, cd, rpm⟩ (play best10) 247).result = (.finished, false, 168) := by decide +kernel
theorem best12_result : ∀ cd, cd ∈ [157, 158] → ∀ rpm,
    (run ⟨12, cd, rpm⟩ (play best12) 247).result = (.finished, false, 168) := by decide +kernel
theorem best14_result : ∀ cd, cd ∈ [157, 158] → ∀ rpm,
    (run ⟨14, cd, rpm⟩ (play best14) 246).result = (.finished, false, 167) := by decide +kernel
theorem falseStart_result : ∀ cd, cd ∈ [157, 158] →
    (run ⟨0, cd, 0⟩ (play falseStart) 169).result = (.finished, true, 90) := by decide +kernel

end Dragster
