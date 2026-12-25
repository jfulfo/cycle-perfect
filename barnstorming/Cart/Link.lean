import Cart.Main
import Barn.Console
/-!
# A second console, with the link as an explicit hypothesis

The proved link from power-on to the rules is in `Cart/Code/Machine.lean`, for the processor model in `Mach/`.  This file is
older.  It is about the separate console of `Barn/Console.lean`, which has its own picture chip and is used for tests; for that
one the link stays a hypothesis.

`Follows ram inp` says that for one stream of inputs `inp` the console of `Barn/Console.lean`, running the bytes `rom` from
power-on with RAM contents `ram`, shows after every frame the variables that the rules give, up to and including the frame
that finishes the game (the rules leave out the landing after it).  It is **not proved**: it
would need a proof about the machine code, and about where the beam is when each sprite is drawn.  Everything below has it
as a hypothesis.  `linkcheck` tests it on recorded inputs, among them the two movies.
-/
namespace Barn

/-- The console with this cartridge after `n` frames. -/
def console (ram : ByteArray) (inp : Nat → Input) (n : Nat) : Con := Con.run (fun a => byte rom a) ram inp n

/-- **The unproved link.** -/
def Follows (ram : ByteArray) (inp : Nat → Input) : Prop :=
  ∀ n, (∀ k, k ≤ n → ¬ Finished (run cart inp k)) → (console ram inp (n + 1)).view = (run cart inp (n + 1)).view

/-- In the console's own RAM: a game is on, and the tenth barn has been counted. -/
def Con.Finished (m : Con) : Prop := m.cell 0xCF % 2 = 1 ∧ m.cell 0xB0 / 128 = 1

/-- The console finishes in movie frame `n` for the first time. -/
def ConsoleFinishesAt (ram : ByteArray) (inp : Nat → Input) (n : Nat) : Prop :=
  (console ram inp (n + 1)).Finished ∧ ∀ k, k < n → ¬ (console ram inp (k + 1)).Finished

theorem finished_view {m : Con} {s : State} (h : m.view = s.view) : m.Finished ↔ Finished s := by
  have h1 : m.cell 0xCF % 2 = s.on.toNat := congrArg (fun l => l.getD 1 0) h
  have h2 : m.cell 0xB0 / 128 = s.fin.toNat := congrArg (fun l => l.getD 3 0) h
  unfold Con.Finished Finished
  rw [h1, h2]
  cases s.on <;> cases s.fin <;> decide

/-- As long as neither has finished, both agree on it. -/
theorem quiet_both {ram : ByteArray} {inp : Nat → Input} (h : Follows ram inp) (n : Nat) :
    (∀ k, k < n → ¬ (console ram inp (k + 1)).Finished) ↔ ∀ k, k < n + 1 → ¬ Finished (run cart inp k) := by
  induction n with
  | zero =>
    refine ⟨fun _ k hk e => ?_, fun _ k hk => absurd hk (Nat.not_lt_zero k)⟩
    have : k = 0 := by omega
    subst this; cases e.1
  | succ n ih =>
    constructor
    · intro H k hk
      have H' := ih.1 fun j hj => H j (by omega)
      by_cases hk' : k < n + 1
      · exact H' k hk'
      · have : k = n + 1 := by omega
        subst this
        rw [← finished_view (h n fun j hj => H' j (by omega))]; exact H n (by omega)
    · intro H k hk
      have H' := ih.2 fun j hj => H j (by omega)
      by_cases hk' : k < n
      · exact H' k hk'
      · have : k = n := by omega
        subst this
        rw [finished_view (h k fun j hj => H j (by omega))]; exact H (k + 1) (by omega)

theorem console_finishes {ram : ByteArray} {inp : Nat → Input} (h : Follows ram inp) (n : Nat) :
    ConsoleFinishesAt ram inp n ↔ FinishesAt cart inp n := by
  unfold ConsoleFinishesAt FinishesAt
  rw [quiet_both h n]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨(finished_view (h n fun j hj => h2 j (by omega))).1 h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨(finished_view (h n fun j hj => h2 j (by omega))).2 h1, h2⟩

/-- **Machine, earliest finish** (given the link for this input): not before movie frame 912. -/
theorem console_bound {ram : ByteArray} {inp : Nat → Input} (h : Follows ram inp) (h0 : (inp 0).reset = false) (n : Nat)
    (hf : ConsoleFinishesAt ram inp n) : 912 ≤ n :=
  cart_finish.1 inp n h0 ((console_finishes h n).1 hf)

/-- **Machine, shortest movie** (given the link for this movie): 833 frames or fewer never finish. -/
theorem console_length {ram : ByteArray} (m : Movie) (h : Follows ram m.input) (h0 : (m.keys 0).reset = false)
    (hm : m.length ≤ 833) (n : Nat) : ¬ (console ram m.input (n + 1)).Finished := by
  have H := cart_length.1 m h0 hm
  rw [finished_view (h n fun k _ => H k)]; exact H (n + 1)

/-- The two movies on the machine, given the link for them. -/
theorem console_movies {ram : ByteArray} (h1 : Follows ram igt912.input) (h2 : Follows ram short913.input) :
    ConsoleFinishesAt ram igt912.input 912 ∧ ConsoleFinishesAt ram short913.input 913 :=
  ⟨(console_finishes h1 _).2 igt912_finishes, (console_finishes h2 _).2 short913_finishes⟩

end Barn
