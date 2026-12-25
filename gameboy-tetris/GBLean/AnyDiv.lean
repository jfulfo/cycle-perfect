/-
  The theorem for every 16-bit value of the divider: the two lowest bits do not
  matter (Low.lean), so the finite checks need only the multiples of 4.
-/
import GBLean.Tables
import GBLean.Low
namespace GB
open Replay

theorem low_run (u : Nat → UInt8) (s : Machine) (b : Sys) (h : Sys.Low s.bus b) (k : Nat) : ∀ n, ∃ b',
    Sys.Low (gameBoy.run u (s, k) n).1.bus b' ∧
    gameBoy.run u (s.on b, k) n = ((gameBoy.run u (s, k) n).1.on b', (gameBoy.run u (s, k) n).2) := by
  intro n
  induction n with
  | zero => exact ⟨b, h, rfl⟩
  | succ n ih =>
    obtain ⟨b1, h1, e1⟩ := ih
    have e : gameBoy.run u (s.on b, k) (n + 1) = gameBoy.tick u (gameBoy.run u (s.on b, k) n) := rfl
    rw [e, e1]
    show ∃ b', Sys.Low (gameBoy.tick u (gameBoy.run u (s, k) n)).1.bus b' ∧ _ = ((gameBoy.tick u (gameBoy.run u (s, k) n)).1.on b', (gameBoy.tick u (gameBoy.run u (s, k) n)).2)
    generalize gameBoy.run u (s, k) n = c at h1 ⊢
    obtain ⟨m, j⟩ := c
    dsimp only at h1 ⊢
    have hd : gameBoy.due (m.on b1) = gameBoy.due m := by
      obtain ⟨_, r, _, rfl⟩ := h1; rfl
    unfold Clocked.tick
    dsimp only
    rw [hd]
    by_cases hh : gameBoy.due m = true
    · rw [ite_eq_left hh, ite_eq_left hh]
      exact ⟨b1.latch (u j), Sys.low_op (fun s => s.latch (u j)) (fun _ _ => Sys.latch_div ..) (fun _ => Sys.latch_dv ..) h1, rfl⟩
    · rw [ite_eq_right hh, ite_eq_right hh]
      obtain ⟨b2, h2, e2⟩ := (Sim.step_sim Sys.lowSim m b1).2 h1 trivial
      exact ⟨b2, h2, by show (Core.step (m.on b1), j) = _; rw [e2]; rfl⟩

theorem low_never {s : Machine} {b : Sys} {u : Nat → UInt8} (h : Sys.Low s.bus b) (n : NeverEnds s u) : NeverEnds (s.on b) u := by
  have key : ∀ n, (gameBoy.run u (s.on b, 0) n).2 = (gameBoy.run u (s, 0) n).2 ∧
      (gameBoy.run u (s.on b, 0) n).1.bus.fault = (gameBoy.run u (s, 0) n).1.bus.fault ∧
      ∀ a, (gameBoy.run u (s.on b, 0) n).1.ram a = (gameBoy.run u (s, 0) n).1.ram a := by
    intro n
    obtain ⟨b', ⟨_, r, _, hb⟩, e⟩ := low_run u s b h 0 n
    rw [e]; subst hb
    exact ⟨rfl, rfl, fun _ => rfl⟩
  obtain ⟨n1, ⟨N, n2⟩, n3, n4⟩ := n
  refine ⟨fun n => (key n).2.1.trans (n1 n), ⟨N, fun n hn => ?_⟩, fun M => ?_, fun F => ?_⟩
  · rw [(key n).2.2, (key n).2.2]; exact n2 n hn
  · obtain ⟨n, h1, h2⟩ := n3 M; exact ⟨n, h1, by rw [(key n).2.2]; exact h2⟩
  · obtain ⟨n, h1⟩ := n4 F; exact ⟨n, by rw [(key n).1]; exact h1⟩

theorem split_div (d : UInt16) : ∃ q r : UInt16, q &&& 3 = 0 ∧ r < 4 ∧ d = q + r := by
  have hl := d.toNat_lt
  refine ⟨UInt16.ofNat (4 * (d.toNat / 4)), UInt16.ofNat (d.toNat % 4), ?_, ?_, ?_⟩
  · rw [Sys.al_iff, UInt16.toNat_ofNat']; omega
  · rw [UInt16.lt_iff_toNat_lt, UInt16.toNat_ofNat']; show d.toNat % 4 % 65536 < 4; omega
  · apply UInt16.toNat_inj.mp
    rw [UInt16.toNat_add, UInt16.toNat_ofNat', UInt16.toNat_ofNat']; omega

/-- **From every start-up state in the set there is an input sequence under
which the game never ends.** -/
theorem Routes.forever_any {rom : ByteArray} {mv : Movie} (r : Routes rom mv) (h : checkTetris rom 0 mv = true)
    (x : Start) : ∃ c, c < 17556 ∧ ∃ u, NeverEnds (x.machine rom c) u := by
  obtain ⟨q, l, hq, hl, hd⟩ := split_div x.div
  obtain ⟨c, hc, u, hu⟩ := r.forever h { x with div := q } hq
  refine ⟨c, hc, u, ?_⟩
  have e : x.machine rom c = (Start.machine rom { x with div := q } c).on ((Start.machine rom { x with div := q } c).bus.addDiv l) := by
    unfold Start.machine; cases x with | mk mo div pos hpos v w hr o h1 h2 h3 h4 => simp only at hd; subst hd; cases mo <;> rfl
  rw [e]
  refine low_never ⟨?_, l, hl, rfl⟩ hu
  unfold Start.machine; cases x.model <;> exact hq

end GB
