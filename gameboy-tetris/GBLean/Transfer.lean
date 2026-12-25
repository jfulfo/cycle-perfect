/-
  From the tracked machine to real machines, for whole input sequences.
-/
import GBLean.Track
import GBLean.Movie
namespace GB
open Replay

/-- the tracked Game Boy as a clocked machine -/
def close (t : Core Tr) : Core Tr := t.on { t.bus with free := false }
/-- One step. As soon as every byte has been written, the memories are known,
and the tracking of unwritten bytes ends. -/
def trStep (t : Core Tr) : Core Tr :=
  let t := Core.step t
  if t.bus.free && t.bus.s.undefN == 0 && t.bus.un.clean && t.bus.s.noVideo then close t else t
def trLatch (t : Core Tr) (i : UInt8) : Core Tr := t.on (t.bus.op (t.bus.s.latch i) false)
def tracked : Clocked (Core Tr) UInt8 where
  instr := trStep
  due t := t.bus.s.clk ≥ frameLen
  latch := trLatch

/-- nothing was noted, and nothing unmodelled has happened -/
def okT (t : Core Tr) : Bool := !t.bus.bad && t.bus.good && t.bus.s.fault == 0

theorem okT_ok {t : Core Tr} (h : okT t = true) : Tr.Ok t.bus ∧ t.bus.s.fault = 0 := by
  simp only [okT, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  exact ⟨⟨h.1.1, h.1.2⟩, h.2⟩

theorem rel_clk {δ : UInt16} {a : Tr} {b : Sys} (r : Tr.Rel δ a b) : b.clk = a.s.clk := by
  obtain ⟨m, rfl, _⟩ := r; rfl
theorem rel_fault {δ : UInt16} {a : Tr} {b : Sys} (r : Tr.Rel δ a b) : b.fault = a.s.fault := by
  obtain ⟨m, rfl, _⟩ := r; rfl

theorem close_rel {δ : UInt16} {t : Core Tr} {b : Sys} (h : t.bus.un.clean = true) (hf : t.bus.free = true)
    (r : Tr.Rel δ t.bus b) : Tr.Rel δ (close t).bus b := by
  obtain ⟨m, rfl, hr⟩ := r
  simp only [hf, ite_true] at hr
  exact ⟨m, rfl, (hr.eq h).symm⟩

/-- a step of the tracked machine is a step of every machine it stands for -/
theorem step_transfer (δ : UInt16) (t : Core Tr) (b : Sys) (r : Tr.Rel δ t.bus b) (o : Tr.Ok (trStep t).bus) :
    ∃ b', Core.step (t.on b) = (trStep t).on b' ∧ Tr.Rel δ (trStep t).bus b' := by
  unfold trStep at o ⊢
  dsimp only at o ⊢
  by_cases h : ((Core.step t).bus.free && (Core.step t).bus.s.undefN == 0 && (Core.step t).bus.un.clean && (Core.step t).bus.s.noVideo) = true
  · rw [ite_eq_left h] at o ⊢
    simp only [Bool.and_eq_true] at h
    have o' : Tr.Ok (Core.step t).bus := by
      refine ⟨o.1, ?_⟩
      have h1 : (Core.step t).bus.s.noTimer = true := by
        have := o.2; simp only [Tr.good, close, Core.on, Bool.not_false, Bool.true_or, Bool.and_true] at this; exact this
      simp only [Tr.good, h1, h.2, Bool.or_true, Bool.and_true]
    obtain ⟨b1, r1, e1⟩ := (Sim.step_sim (Tr.trackSim δ) t b).2 r o'
    exact ⟨b1, e1, close_rel h.1.2 h.1.1.1 r1⟩
  · rw [ite_eq_right h] at o ⊢
    obtain ⟨b1, r1, e1⟩ := (Sim.step_sim (Tr.trackSim δ) t b).2 r o
    exact ⟨b1, e1, r1⟩

theorem go_ok (k : Nat) (t : Core Tr) (acc : Nat) (x : Core Tr × Nat)
    (h : tracked.go okT (fun _ => 0) k t acc = some x) : okT t = true := by
  cases k with
  | zero => simp [Clocked.go] at h
  | succ k =>
    unfold Clocked.go at h
    split at h
    · assumption
    · cases h

theorem go_transfer (δ : UInt16) : ∀ k (t : Core Tr) acc t' acc' (b : Sys),
    tracked.go okT (fun _ => 0) k t acc = some (t', acc') → Tr.Rel δ t.bus b →
    ∃ b', gameBoy.go noFault (fun _ => 0) k (t.on b) acc = some (t'.on b', acc') ∧ Tr.Rel δ t'.bus b' := by
  intro k
  induction k with
  | zero => intro t acc t' acc' b h; simp [Clocked.go] at h
  | succ k ih =>
    intro t acc t' acc' b h r
    unfold Clocked.go at h
    split at h
    case isFalse => cases h
    case isTrue hok =>
    have hf : noFault (t.on b) = true := by
      simp only [noFault, beq_iff_eq]
      exact (rel_fault r).trans (okT_ok hok).2
    unfold Clocked.go
    rw [ite_eq_left hf]
    dsimp only at h ⊢
    have hd : gameBoy.due (t.on b) = tracked.due t := by
      show decide (b.clk ≥ frameLen) = decide (t.bus.s.clk ≥ frameLen)
      rw [rel_clk r]
    rw [hd]
    split at h
    case isTrue hdue =>
      rw [ite_eq_left hdue]
      injection h with h; injection h with h1 h2
      subst h1; subst h2
      exact ⟨b, rfl, r⟩
    case isFalse hdue =>
      rw [ite_eq_right hdue]
      have o := (okT_ok (go_ok _ _ _ _ h)).1
      obtain ⟨b1, e1, r1⟩ := step_transfer δ t b r o
      have e2 : gameBoy.instr (t.on b) = (trStep t).on b1 := e1
      rw [e2]
      exact ih _ _ _ _ b1 h r1

theorem latch_rel {δ : UInt16} {a : Tr} {b : Sys} (i : UInt8) (r : Tr.Rel δ a b) :
    Tr.Rel δ (a.op (a.s.latch i) false) (b.latch i) :=
  Tr.rel_op (f := fun s => s.latch i) (Sys.latch_div ..) (fun _ _ => Sys.latch_mem ..)
    (fun _ => Tr.keep (f := fun s => s.latch i) fun _ => Sys.latch_mem ..) r

theorem frames_transfer (δ : UInt16) (fuel : Nat) : ∀ is (t : Core Tr) acc t' acc' (b : Sys),
    tracked.frames okT (fun _ => 0) fuel is t acc = some (t', acc') → Tr.Rel δ t.bus b →
    ∃ b', gameBoy.frames noFault (fun _ => 0) fuel is (t.on b) acc = some (t'.on b', acc') ∧ Tr.Rel δ t'.bus b' := by
  intro is
  induction is with
  | nil =>
    intro t acc t' acc' b h r
    simp only [Clocked.frames, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1; subst h2
    exact ⟨b, rfl, r⟩
  | cons i is ih =>
    intro t acc t' acc' b h r
    unfold Clocked.frames at h
    split at h
    case isFalse => cases h
    case isTrue hdue =>
    split at h
    case h_2 => cases h
    case h_1 t1 acc1 hgo =>
    obtain ⟨b1, e1, r1⟩ := go_transfer δ _ _ _ _ _ (b.latch i) hgo (latch_rel i r)
    obtain ⟨b2, e2, r2⟩ := ih _ _ _ _ b1 h r1
    refine ⟨b2, ?_, r2⟩
    unfold Clocked.frames
    have hd : gameBoy.due (t.on b) = true := by
      rw [← hdue]
      show decide (b.clk ≥ frameLen) = decide (t.bus.s.clk ≥ frameLen)
      rw [rel_clk r]
    rw [ite_eq_left hd]
    have e1' : gameBoy.go noFault (fun _ => 0) fuel (gameBoy.latch (t.on b) i) acc = some (t1.on b1, acc1) := e1
    rw [e1']
    exact e2

/-- running two input sequences one after the other -/
theorem frames_app {σ ι : Type} (M : Clocked σ ι) (ok : σ → Bool) (mask : σ → Nat) (fuel : Nat) :
    ∀ (xs ys : List ι) s acc, M.frames ok mask fuel (xs ++ ys) s acc =
      (M.frames ok mask fuel xs s acc).bind fun p => M.frames ok mask fuel ys p.1 p.2 := by
  intro xs
  induction xs with
  | nil => intro ys s acc; rfl
  | cons i is ih =>
    intro ys s acc
    show Clocked.frames M ok mask fuel (i :: (is ++ ys)) s acc = _
    unfold Clocked.frames
    split
    · split
      · rw [ih]; congr 1; funext p; cases ys <;> rfl
      · rfl
    · rfl

/-! ### Going from one state to another, up to the divider -/

/-- `t` with another divider -/
def setDiv (t : Core Tr) (d : UInt16) : Core Tr := t.on { t.bus with s := { t.bus.s with div := d } }

/-- On every real machine that `t` stands for, some input sequence leads to one
that `t'` stands for, and moves the divider on by `d` more than `t` to `t'` does. -/
def Reach (t t' : Core Tr) (d : UInt16) : Prop :=
  ∀ δ b, Tr.Rel δ t.bus b → ∃ is b',
    gameBoy.frames noFault (fun _ => 0) frameFuel is (t.on b) 0 = some (t'.on b', 0) ∧ Tr.Rel (δ + d) t'.bus b'

theorem acc_zero : ∀ is (t : Core Tr) t' acc', tracked.frames okT (fun _ => 0) frameFuel is t 0 = some (t', acc') → acc' = 0 := by
  have hg : ∀ k (t : Core Tr) t' acc', tracked.go okT (fun _ => 0) k t 0 = some (t', acc') → acc' = 0 := by
    intro k
    induction k with
    | zero => intro t t' acc' h; simp [Clocked.go] at h
    | succ k ih =>
      intro t t' acc' h
      unfold Clocked.go at h
      split at h
      · dsimp only at h
        split at h
        · injection h with h; injection h with _ h2; exact h2.symm
        · exact ih _ _ _ h
      · cases h
  intro is
  induction is with
  | nil => intro t t' acc' h; simp only [Clocked.frames, Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
  | cons i is ih =>
    intro t t' acc' h
    unfold Clocked.frames at h
    split at h
    · split at h
      · rename_i t1 acc1 hgo
        have := hg _ _ _ _ hgo; subst this
        exact ih _ _ _ h
      · cases h
    · cases h

theorem rel_setDiv {δ d : UInt16} {t : Core Tr} {b : Sys} (r : Tr.Rel δ t.bus b) :
    Tr.Rel (δ + (t.bus.s.div - d)) (setDiv t d).bus b := by
  obtain ⟨m, rfl, hr⟩ := r
  refine ⟨m, ?_, hr⟩
  simp only [setDiv, Core.on, Sys.addDiv, Sys.putMem, Sys.mk.injEq, true_and, and_true]
  rw [UInt16.add_comm δ, ← UInt16.add_assoc, UInt16.add_comm d, UInt16.sub_add_cancel]

/-- what the checks below establish -/
theorem reach_of_run {t r t' : Core Tr} {is : List UInt8} {acc : Nat}
    (h : tracked.frames okT (fun _ => 0) frameFuel is t 0 = some (r, acc))
    (he : setDiv r t'.bus.s.div = t') : Reach t t' (r.bus.s.div - t'.bus.s.div) := by
  intro δ b rel
  have ha := acc_zero _ _ _ _ h; subst ha
  obtain ⟨b', e, r'⟩ := frames_transfer δ frameFuel _ _ _ _ _ b h rel
  refine ⟨is, b', ?_, ?_⟩
  · rw [e, ← he]; rfl
  · have := rel_setDiv (d := t'.bus.s.div) r'
    rw [he] at this
    exact this

theorem Reach.trans {t1 t2 t3 : Core Tr} {d e : UInt16} (h1 : Reach t1 t2 d) (h2 : Reach t2 t3 e) :
    Reach t1 t3 (d + e) := by
  intro δ b r
  obtain ⟨is, b', e1, r1⟩ := h1 δ b r
  obtain ⟨js, b'', e2, r2⟩ := h2 _ b' r1
  refine ⟨is ++ js, b'', ?_, by rw [← UInt16.add_assoc]; exact r2⟩
  rw [frames_app, e1]; exact e2

/-- a real machine whose divider is not ahead is the tracked one -/
theorem rel_zero {t : Core Tr} {b : Sys} (hf : t.bus.free = false) (r : Tr.Rel 0 t.bus b) : b = t.bus.s := by
  obtain ⟨m, rfl, hr⟩ := r
  simp only [hf, Bool.false_eq_true, ite_false] at hr
  subst hr
  simp [Sys.addDiv, Sys.putMem, Sys.mem]

end GB
