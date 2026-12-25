import DKL.Check
/-!
# Donkey Kong: a loop of inputs that scores for ever, in this SIMPLE model of the board

The model is `DKL/Board.lean`, with one assumption about the hardware that matters here: a DMA copy of `n` bytes always holds the CPU for `8 n + 4` cycles.
The waits of the CPU at the video RAM, which `../real.cpp` has, are not in this model, so this theorem says nothing about the loop that `../check.sh` plays.
-/
namespace DKL

theorem cycle_add (w : UInt32) (n : Nat) (s : M) (p : Nat) : cycle w n s p = ((cycle w n s 0).1, p + (cycle w n s 0).2) := by
  induction n generalizing s p with
  | zero => simp [cycle]
  | succ n ih =>
    unfold cycle
    split
    · split
      · exact ih _ _
      · split
        · exact ih _ _
        · dsimp only
          rw [ih, ih (step w s) (if award s == 0 then 0 else 0 + award s)]
          split
          · simp
          · simp [Nat.add_assoc]
    · simp

theorem frame_add (w : UInt32) (s : M) (p : Nat) (i : Input) : frame w (s, p) i = ((frame w (s, 0) i).1, p + (frame w (s, 0) i).2) := cycle_add ..

theorem play_add (w : UInt32) (is : List Input) (s : M) (p : Nat) : play w (s, p) is = ((play w (s, 0) is).1, p + (play w (s, 0) is).2) := by
  induction is generalizing s p with
  | nil => simp [play]
  | cons i is ih =>
    have h (q : Nat) : play w (s, q) (i :: is) = play w (frame w (s, q) i) is := rfl
    rw [h, h, frame_add, ih, ih (frame w (s, 0) i).1 (frame w (s, 0) i).2]
    simp [Nat.add_assoc]

theorem play_append (w : UInt32) (s : M × Nat) (a b : List Input) : play w s (a ++ b) = play w (play w s a) b := List.foldl_append ..

/-- the calculation, 919,816 frames; this trusts Lean's compiler -/
theorem check_ok : check () = true := by native_decide

theorem start_ok : begin_.2 = 1153500 ∧ begin_.1.bad = false ∧ play 4 (begin_.1, 0) lap = (begin_.1, 2000000) := by
  have h := check_ok
  unfold check at h
  rw [show play 4 (powerOn rom, 0) start = begin_ from rfl] at h
  generalize begin_ = x at h ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1.1.1.2, h.1.1.1.1.2, h.2⟩

/-- the loop begins in a running game (600A = 0C) on the barrel screen (6227 = 1) of level 1 (6229 = 1) -/
theorem begin_playing : begin_.1.mem.get! 0x600A = 0x0C ∧ begin_.1.mem.get! 0x6227 = 1 ∧ begin_.1.mem.get! 0x6229 = 1 := by
  have h := check_ok
  unfold check at h
  rw [show play 4 (powerOn rom, 0) start = begin_ from rfl] at h
  generalize begin_ = x at h ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1.2, h.1.1.2, h.1.2⟩

theorem lengths : start.length = 329992 ∧ lap.length = 589824 := by
  have h := check_ok
  unfold check at h
  generalize play 4 (powerOn rom, 0) start = x at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2⟩

/-- a list `n` times -/
def times (l : List Input) : Nat → List Input
  | 0 => []
  | n + 1 => times l n ++ l

/-- the argument for any machine state and any inputs: what comes back once, comes back for ever -/
theorem loop_of (w : UInt32) (s0 x : M × Nat) (a l : List Input) (k : Nat) (h0 : play w s0 a = x) (h : play w (x.1, 0) l = (x.1, k)) (n : Nat) :
    play w s0 (a ++ times l n) = (x.1, x.2 + n * k) := by
  induction n with
  | zero => simp [times, h0]
  | succ n ih =>
    rw [times, ← List.append_assoc, play_append, ih, play_add, h]
    simp [Nat.add_mul, Nat.add_assoc]

/-- After power-on, the start and any number of laps, the machine is in one and the same state, and every lap has added exactly 2,000,000 points. -/
theorem endless (n : Nat) : play 4 (powerOn rom, 0) (start ++ times lap n) = (begin_.1, 1153500 + n * 2000000) := by
  have h := loop_of 4 (powerOn rom, 0) begin_ start lap 2000000 rfl start_ok.2.2 n
  rw [start_ok.1] at h
  exact h

/-- positions of a real stick (at most one direction), jump button, coin, start button -/
def Real (i : Input) : Prop := i ∈ [((0x00, 0) : Input), (0x01, 0), (0x02, 0), (0x04, 0), (0x08, 0), (0x10, 0), (0x11, 0), (0x12, 0), (0x00, 0x80), (0x00, 0x04)]

theorem letter_real {c : Char} {i : Input} (h : letter c = some i) : Real i := by
  unfold letter at h
  repeat' split at h
  all_goals first | (cases h; simp [Real]) | cases h

theorem inputs_real {s : String} : ∀ i ∈ inputs s, Real i := by
  intro i hi
  obtain ⟨c, _, h⟩ := List.mem_filterMap.1 hi
  exact letter_real h

theorem times_real {l : List Input} (h : ∀ i ∈ l, Real i) : ∀ n, ∀ i ∈ times l n, Real i
  | 0, _, hi => by cases hi
  | n + 1, i, hi => (List.mem_append.1 hi).elim (times_real h n i) (h i)

theorem unbounded_of {s0 x : M × Nat} {a l : List Input} (ha : ∀ i ∈ a, Real i) (hl : ∀ i ∈ l, Real i) (hb : x.1.bad = false) {c : Nat}
    (h : ∀ n, play 4 s0 (a ++ times l n) = (x.1, c + n * 2000000)) (P : Nat) :
    ∃ is : List Input, (∀ i ∈ is, Real i) ∧ P ≤ (play 4 s0 is).2 ∧ (play 4 s0 is).1.bad = false :=
  ⟨a ++ times l P, fun i hi => (List.mem_append.1 hi).elim (ha i) (times_real hl P i), by rw [h]; dsimp only; omega, by rw [h]; exact hb⟩

/-- For every number of points there is a finite sequence of inputs of a real stick and its buttons, from power-on, after which the program has added at least so many
points; `bad = false`: up to there nothing has happened that the model does not cover (once set, `bad` is never cleared). -/
theorem unbounded (P : Nat) : ∃ is : List Input, (∀ i ∈ is, Real i) ∧ P ≤ (play 4 (powerOn rom, 0) is).2 ∧ (play 4 (powerOn rom, 0) is).1.bad = false :=
  unbounded_of inputs_real inputs_real start_ok.2.1 endless P
end DKL
