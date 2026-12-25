/-
  Game-independent theorems (taken unchanged from the gb-lean project): a deterministic machine that is brought back to a
  state it has already been in repeats forever.

  Nothing in this file mentions the Game Boy.  Everything is proved from
  determinism (the step is a function) alone.
-/
namespace Replay

/-- The infinite input that plays `pre` once and then `loop` for ever. -/
def script {ι : Type} (pre loop : List ι) (hne : loop ≠ []) (n : Nat) : ι :=
  if h : n < pre.length then pre[n]
  else loop[(n - pre.length) % loop.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hne))

theorem script_pre {ι : Type} {pre loop : List ι} {hne : loop ≠ []} {n : Nat}
    (h : n < pre.length) : script pre loop hne n = pre[n] := by
  simp [script, h]

theorem script_loop {ι : Type} {pre loop : List ι} {hne : loop ≠ []} (k : Nat) {i : Nat}
    (h : i < loop.length) :
    script pre loop hne (pre.length + k * loop.length + i) = loop[i] := by
  have h1 : ¬ (pre.length + k * loop.length + i < pre.length) := by omega
  have h2 : (pre.length + k * loop.length + i - pre.length) % loop.length = i := by
    rw [show pre.length + k * loop.length + i - pre.length = i + k * loop.length by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
  simp only [script, h1, dite_false, h2]

/-- After the prefix the input is periodic with the length of the loop. -/
theorem script_periodic {ι : Type} (pre loop : List ι) (hne : loop ≠ []) (n : Nat)
    (h : pre.length ≤ n) :
    script pre loop hne (n + loop.length) = script pre loop hne n := by
  have h1 : ¬ (n + loop.length < pre.length) := by omega
  have h2 : ¬ (n < pre.length) := by omega
  have h3 : (n + loop.length - pre.length) % loop.length = (n - pre.length) % loop.length := by
    rw [show n + loop.length - pre.length = (n - pre.length) + loop.length by omega,
      Nat.add_mod_right]
  simp only [script, h1, h2, dite_false, h3]

/-! ## The basic theorem -/

section Basic
variable {σ ι : Type}

/-- run a finite input script -/
def run (step : σ → ι → σ) (s : σ) (inputs : List ι) : σ := inputs.foldl step s

/-- run an infinite input stream: the state after `n` inputs -/
def runStream (step : σ → ι → σ) (s : σ) (u : Nat → ι) : Nat → σ
  | 0 => s
  | n + 1 => step (runStream step s u n) (u n)

theorem runStream_add (step : σ → ι → σ) (s : σ) (u : Nat → ι) (m : Nat) (is : List ι)
    (h : ∀ i, (hi : i < is.length) → u (m + i) = is[i]) :
    ∀ k, k ≤ is.length → runStream step s u (m + k) = run step (runStream step s u m) (is.take k) := by
  intro k hk
  induction k with
  | zero => simp [run]
  | succ k ih =>
    have hk' : k < is.length := hk
    have ht : is.take (k + 1) = is.take k ++ [is[k]] := List.take_succ_eq_append_getElem hk'
    rw [show m + (k + 1) = (m + k) + 1 by omega, runStream, ih (by omega), h k hk', run, run, ht,
      List.foldl_append]
    rfl

/-- **Replay theorem.**  If `pre` leads from `s0` to `S`, the non-empty script
`loop` leads from `S` back to exactly `S`, and no state passed on the way round
the loop is `bad`, then the infinite input `script pre loop` (play `pre`, then
`loop` again and again) never meets a `bad` state once `pre` is over. -/
theorem replay_loop_forever (step : σ → ι → σ) (bad : σ → Prop) (s0 : σ)
    (pre loop : List ι) (hne : loop ≠ [])
    (hloop : run step (run step s0 pre) loop = run step s0 pre)
    (hgood : ∀ k, k < loop.length → ¬ bad (run step (run step s0 pre) (loop.take k))) :
    ∀ n, pre.length ≤ n → ¬ bad (runStream step s0 (script pre loop hne) n) := by
  have hpos : 0 < loop.length := List.length_pos_iff.mpr hne
  have hP : runStream step s0 (script pre loop hne) pre.length = run step s0 pre := by
    have := runStream_add step s0 (script pre loop hne) 0 pre
      (fun i hi => by rw [Nat.zero_add]; exact script_pre hi) pre.length (Nat.le_refl _)
    simpa [runStream] using this
  have hall : ∀ q r, r ≤ loop.length →
      runStream step s0 (script pre loop hne) (pre.length + q * loop.length + r)
        = run step (run step s0 pre) (loop.take r) := by
    intro q
    induction q with
    | zero =>
      intro r hr
      have := runStream_add step s0 (script pre loop hne) (pre.length + 0 * loop.length) loop
        (fun i hi => script_loop 0 hi) r hr
      simpa [hP] using this
    | succ q ih =>
      intro r hr
      have hq : runStream step s0 (script pre loop hne) (pre.length + (q + 1) * loop.length)
          = run step s0 pre := by
        have := ih loop.length (Nat.le_refl _)
        rw [List.take_length, hloop] at this
        rw [← this, Nat.succ_mul, Nat.add_assoc]
      have := runStream_add step s0 (script pre loop hne) (pre.length + (q + 1) * loop.length) loop
        (fun i hi => script_loop (q + 1) hi) r hr
      rw [this, hq]
  intro n hn
  have hdm := Nat.div_add_mod (n - pre.length) loop.length
  have hr : (n - pre.length) % loop.length < loop.length := Nat.mod_lt _ hpos
  have hn' : n = pre.length + (n - pre.length) / loop.length * loop.length
      + (n - pre.length) % loop.length := by
    rw [Nat.mul_comm ((n - pre.length) / loop.length)]; omega
  rw [hn', hall _ _ (Nat.le_of_lt hr)]
  exact hgood _ hr

end Basic

/-! ## The same for a machine that samples its input on a clock

The Game Boy does not take one input per step: it executes instructions, and
the movie supplies a new joypad byte once per 17556 M-cycles.  So the theorem
actually used talks about *every instruction boundary*, not only about the
moments at which input is taken. -/

structure Clocked (σ ι : Type) where
  /-- execute one instruction -/
  instr : σ → σ
  /-- is the next input due? -/
  due   : σ → Bool
  /-- take an input (and account for the frame that has elapsed) -/
  latch : σ → ι → σ

namespace Clocked
variable {σ ι : Type} (M : Clocked σ ι)

/-- One step under an infinite input `u`.  The second component counts the
inputs taken so far. -/
def tick (u : Nat → ι) (c : σ × Nat) : σ × Nat :=
  if M.due c.1 then (M.latch c.1 (u c.2), c.2 + 1) else (M.instr c.1, c.2)

/-- The run under an infinite input: configuration after `n` steps. -/
def run (u : Nat → ι) (c : σ × Nat) : Nat → σ × Nat
  | 0 => c
  | n + 1 => M.tick u (run u c n)

theorem run_add (u : Nat → ι) (c : σ × Nat) (m n : Nat) :
    M.run u c (m + n) = M.run u (M.run u c m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, run, run, ih]

theorem run_one_due (u : Nat → ι) (s : σ) (n : Nat) (h : M.due s = true) :
    M.run u (s, n) 1 = (M.latch s (u n), n + 1) := by
  show M.tick u (s, n) = _
  unfold tick; exact ite_eq_left h

theorem run_one_instr (u : Nat → ι) (s : σ) (n : Nat) (h : ¬ M.due s = true) :
    M.run u (s, n) 1 = (M.instr s, n) := by
  show M.tick u (s, n) = _
  unfold tick; exact ite_eq_right h

/-- Inputs are never un-taken. -/
theorem count_mono (u : Nat → ι) (c : σ × Nat) (m n : Nat) (h : m ≤ n) :
    (M.run u c m).2 ≤ (M.run u c n).2 := by
  induction n with
  | zero => have : m = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ n ih =>
    rcases Nat.lt_or_ge n m with h' | h'
    · have : m = n + 1 := by omega
      subst this; exact Nat.le_refl _
    · refine Nat.le_trans (ih h') ?_
      simp only [run, tick]; split <;> simp

/-- Run instructions until the next input is due.  Fails if `ok` is false at any
boundary or the fuel runs out; collects in `acc` the bits of `mask`. -/
@[specialize] def go (ok : σ → Bool) (mask : σ → Nat) : Nat → σ → Nat → Option (σ × Nat)
  | 0, _, _ => none
  | k + 1, s, acc =>
    if ok s then
      let acc := acc ||| mask s
      if M.due s then some (s, acc) else go ok mask k (M.instr s) acc
    else none

/-- Run one frame per input. -/
@[specialize] def frames (ok : σ → Bool) (mask : σ → Nat) (fuel : Nat) :
    List ι → σ → Nat → Option (σ × Nat)
  | [], s, acc => some (s, acc)
  | i :: is, s, acc =>
    if M.due s then
      match go M ok mask fuel (M.latch s i) acc with
      | some (s', acc') => frames ok mask fuel is s' acc'
      | none => none
    else none

theorem go_sound (ok : σ → Bool) (mask : σ → Nat) (u : Nat → ι) (n : Nat) :
    ∀ k s acc s' acc', M.go ok mask k s acc = some (s', acc') →
    ∃ m, M.run u (s, n) m = (s', n) ∧
      (∀ j, j ≤ m → ok (M.run u (s, n) j).1 = true) ∧
      (∀ b, acc'.testBit b = true → acc.testBit b = true ∨
        ∃ j, j ≤ m ∧ (mask (M.run u (s, n) j).1).testBit b = true) := by
  intro k
  induction k with
  | zero => intro s acc s' acc' h; simp [go] at h
  | succ k ih =>
    intro s acc s' acc' h
    unfold go at h
    split at h
    case isFalse => cases h
    case isTrue hok =>
    simp only at h
    split at h
    case isTrue hdue =>
      injection h with h; injection h with h1 h2
      subst h1; subst h2
      refine ⟨0, rfl, ?_, ?_⟩
      · intro j hj
        have : j = 0 := by omega
        subst this; exact hok
      · intro b hb
        rw [Nat.testBit_or, Bool.or_eq_true] at hb
        rcases hb with hb | hb
        · exact Or.inl hb
        · exact Or.inr ⟨0, Nat.le_refl _, hb⟩
    case isFalse hdue =>
      obtain ⟨m, h1, h2, h3⟩ := ih _ _ _ _ h
      have hstep : ∀ j, M.run u (s, n) (1 + j) = M.run u (M.instr s, n) j := by
        intro j
        rw [run_add, M.run_one_instr u s n hdue]
      refine ⟨1 + m, ?_, ?_, ?_⟩
      · rw [hstep, h1]
      · intro j hj
        cases j with
        | zero => exact hok
        | succ j => rw [Nat.add_comm j 1, hstep]; exact h2 j (by omega)
      · intro b hb
        rcases h3 b hb with hb | ⟨j, hj, hb⟩
        · rw [Nat.testBit_or, Bool.or_eq_true] at hb
          rcases hb with hb | hb
          · exact Or.inl hb
          · exact Or.inr ⟨0, Nat.zero_le _, hb⟩
        · exact Or.inr ⟨1 + j, by omega, by rw [hstep]; exact hb⟩

theorem frames_sound (ok : σ → Bool) (mask : σ → Nat) (fuel : Nat) (u : Nat → ι) :
    ∀ is s acc s' acc' n, M.frames ok mask fuel is s acc = some (s', acc') →
    (∀ i, (hi : i < is.length) → u (n + i) = is[i]) →
    ∃ m, is.length ≤ m ∧ M.run u (s, n) m = (s', n + is.length) ∧
      (∀ j, 0 < j → j ≤ m → ok (M.run u (s, n) j).1 = true) ∧
      (∀ b, acc'.testBit b = true → acc.testBit b = true ∨
        ∃ j, 0 < j ∧ j ≤ m ∧ (mask (M.run u (s, n) j).1).testBit b = true) := by
  intro is
  induction is with
  | nil =>
    intro s acc s' acc' n h _
    simp only [frames, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1; subst h2
    exact ⟨0, Nat.le_refl _, rfl, fun j h0 hj => absurd hj (by omega), fun b hb => Or.inl hb⟩
  | cons i is ih =>
    intro s acc s' acc' n h hu
    unfold frames at h
    split at h
    case isFalse => cases h
    case isTrue hdue =>
    split at h
    case h_2 => cases h
    case h_1 s1 acc1 hgo =>
    obtain ⟨m1, r1, o1, b1⟩ := M.go_sound ok mask u (n + 1) _ _ _ _ _ hgo
    obtain ⟨m2, l2, r2, o2, b2⟩ := ih s1 acc1 s' acc' (n + 1) h (by
      intro j hj
      have := hu (j + 1) (by simp only [List.length_cons]; omega)
      simp only [List.getElem_cons_succ] at this
      rw [← this]; congr 1; omega)
    have hu0 : u n = i := by
      have := hu 0 (by simp)
      simpa using this
    have hstep : ∀ j, M.run u (s, n) (1 + j) = M.run u (M.latch s i, n + 1) j := by
      intro j
      rw [run_add, M.run_one_due u s n hdue, hu0]
    have hstep2 : ∀ j, M.run u (s, n) (1 + m1 + j) = M.run u (s1, n + 1) j := by
      intro j; rw [run_add, hstep, r1]
    refine ⟨1 + m1 + m2, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons]; omega
    · rw [hstep2, r2]; simp only [List.length_cons]; congr 1; omega
    · intro j h0 hj
      rcases Nat.lt_or_ge m1 (j - 1) with h' | h'
      · rw [show j = 1 + m1 + (j - 1 - m1) by omega, hstep2]
        exact o2 _ (by omega) (by omega)
      · rw [show j = 1 + (j - 1) by omega, hstep]
        exact o1 _ h'
    · intro b hb
      rcases b2 b hb with hb | ⟨j, h0, hj, hb⟩
      · rcases b1 b hb with hb | ⟨j, hj, hb⟩
        · exact Or.inl hb
        · exact Or.inr ⟨1 + j, by omega, by omega, by rw [hstep]; exact hb⟩
      · exact Or.inr ⟨1 + m1 + j, by omega, by omega, by rw [hstep2]; exact hb⟩

/-- **Replay theorem at instruction granularity.**

Suppose the finite checks succeed: `pre` runs from `s0` to `S` with `okP` true
throughout, and `loop` runs from `S` back to exactly `S` with `okL` true
throughout, having seen the `mask` bits in `hits`.  Then under the infinite
input "`pre`, then `loop` for ever":

1. every boundary after the first input satisfies `okP` or lies in the loop part;
2. every boundary in the loop part (more than `pre.length` inputs taken) satisfies `okL`;
3. every bit in `hits` is seen again after any given point;
4. the run never gets stuck: any number of inputs is eventually taken. -/
theorem forever (okP okL : σ → Bool) (mask : σ → Nat) (fuel : Nat) (s0 S : σ)
    (pre loop : List ι) (hne : loop ≠ []) (a hits : Nat)
    (hpre : M.frames okP (fun _ => 0) fuel pre s0 0 = some (S, a))
    (hloop : M.frames okL mask fuel loop S 0 = some (S, hits)) :
    let c := M.run (script pre loop hne) (s0, 0)
    (∀ n, 0 < n → (c n).2 ≤ pre.length → okP (c n).1 = true) ∧
    (∀ n, pre.length < (c n).2 → okL (c n).1 = true) ∧
    (∀ b, hits.testBit b = true → ∀ N, ∃ n, N ≤ n ∧ pre.length < (c n).2 ∧
      (mask (c n).1).testBit b = true) ∧
    (∀ F, ∃ n, F ≤ (c n).2) := by
  intro c
  have hpos : 0 < loop.length := List.length_pos_iff.mpr hne
  obtain ⟨N0, _, rN0, oN0, _⟩ := M.frames_sound okP (fun _ => 0) fuel (script pre loop hne)
    pre s0 0 S a 0 hpre (fun i hi => by rw [Nat.zero_add]; exact script_pre hi)
  rw [Nat.zero_add] at rN0
  -- one more lap, from wherever lap k starts
  have lap : ∀ k, ∃ m, loop.length ≤ m ∧
      M.run (script pre loop hne) (S, pre.length + k * loop.length) m
        = (S, pre.length + (k + 1) * loop.length) ∧
      (∀ j, 0 < j → j ≤ m →
        okL (M.run (script pre loop hne) (S, pre.length + k * loop.length) j).1 = true) ∧
      (∀ b, hits.testBit b = true → ∃ j, 0 < j ∧ j ≤ m ∧
        (mask (M.run (script pre loop hne) (S, pre.length + k * loop.length) j).1).testBit b = true) := by
    intro k
    obtain ⟨m, l, r, o, bb⟩ := M.frames_sound okL mask fuel (script pre loop hne) loop S 0 S hits
      (pre.length + k * loop.length) hloop (fun i hi => script_loop k hi)
    refine ⟨m, l, ?_, o, ?_⟩
    · rw [r, Nat.succ_mul, Nat.add_assoc]
    · intro b hb
      rcases bb b hb with h | h
      · simp at h
      · exact h
  -- lap k starts at some time ≥ k, and everything between is ok
  have start : ∀ k, ∃ T, N0 + k ≤ T ∧ c T = (S, pre.length + k * loop.length) ∧
      (∀ j, N0 < j → j ≤ T → okL (c j).1 = true) := by
    intro k
    induction k with
    | zero => exact ⟨N0, Nat.le_refl _, by simpa using rN0, fun j h1 h2 => absurd h2 (by omega)⟩
    | succ k ih =>
      obtain ⟨T, hT, rT, oT⟩ := ih
      obtain ⟨m, l, r, o, _⟩ := lap k
      refine ⟨T + m, by omega, ?_, ?_⟩
      · show M.run _ _ (T + m) = _
        rw [run_add]
        show M.run _ (c T) m = _
        rw [rT, r]
      · intro j h1 h2
        rcases Nat.lt_or_ge T j with h | h
        · show okL (M.run _ _ j).1 = true
          rw [show j = T + (j - T) by omega, run_add]
          show okL (M.run _ (c T) (j - T)).1 = true
          rw [rT]
          exact o _ (by omega) (by omega)
        · exact oT j h1 h
  have after : ∀ n, pre.length < (c n).2 → N0 < n := by
    intro n hn
    rcases Nat.lt_or_ge N0 n with h | h
    · exact h
    · have := M.count_mono (script pre loop hne) (s0, 0) n N0 h
      rw [rN0] at this
      exact absurd hn (by show ¬ _ < (M.run _ _ n).2; omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n h0 hn
    rcases Nat.lt_or_ge N0 n with h | h
    · -- impossible: just after N0 the first loop input is taken
      exfalso
      obtain ⟨m, l, r, _, _⟩ := lap 0
      obtain ⟨T, hT, rT, _⟩ := start 0
      -- S is due, so the count increases at N0 + 1
      have hdue : M.due S = true := by
        cases hl : loop with
        | nil => exact absurd hl hne
        | cons i is =>
          rw [hl] at hloop
          unfold frames at hloop
          split at hloop
          · assumption
          · cases hloop
      have h1 : (c (N0 + 1)).2 = pre.length + 1 := by
        show (M.tick _ (M.run _ _ N0)).2 = _
        rw [rN0]; exact congrArg Prod.snd (M.run_one_due (script pre loop hne) S pre.length hdue)
      have := M.count_mono (script pre loop hne) (s0, 0) (N0 + 1) n h
      have h2 : (c (N0 + 1)).2 ≤ (c n).2 := this
      omega
    · exact oN0 n h0 h
  · intro n hn
    have hN := after n hn
    obtain ⟨T, hT, _, oT⟩ := start n
    exact oT n hN (by omega)
  · intro b hb N
    obtain ⟨T, hT, rT, _⟩ := start N
    obtain ⟨m, l, r, _, bb⟩ := lap N
    obtain ⟨j, h0, hj, hb⟩ := bb b hb
    have hc : c (T + j) = M.run (script pre loop hne) (S, pre.length + N * loop.length) j := by
      show M.run _ _ (T + j) = _
      rw [run_add]
      show M.run _ (c T) j = _
      rw [rT]
    refine ⟨T + j, by omega, ?_, by rw [hc]; exact hb⟩
    have hdue : M.due S = true := by
      cases hl : loop with
      | nil => exact absurd hl hne
      | cons i is =>
        rw [hl] at hloop
        unfold frames at hloop
        split at hloop
        · assumption
        · cases hloop
    have h1 := M.count_mono (script pre loop hne) (S, pre.length + N * loop.length) 1 j h0
    have h2 : (M.run (script pre loop hne) (S, pre.length + N * loop.length) 1).2
        = pre.length + N * loop.length + 1 := by
      rw [M.run_one_due _ _ _ hdue]
    rw [hc]
    omega
  · intro F
    obtain ⟨T, _, rT, _⟩ := start F
    refine ⟨T, ?_⟩
    rw [rT]
    have : F * 1 ≤ F * loop.length := Nat.mul_le_mul_left F hpos
    show F ≤ pre.length + F * loop.length
    omega

end Clocked
end Replay
