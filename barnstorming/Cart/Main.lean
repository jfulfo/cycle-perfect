import Cart.Replay
import Barn.Length
/-!
# The two bounds for the cartridge

What these theorems speak about is `cart`: the rules of `Barn/Rules.lean` with the bytes of the cartridge and with the contact
tables.  That the machine code follows these rules is proved in `Cart/Code/Machine.lean`.  **Not proved in Lean**: that the
picture chip finds the contacts in the tables.  That is tested; see README.md.
-/
namespace Barn

theorem mill_front : ∀ y, y < 64 → ∀ x, x < 2 → ∀ pa, pa < 3 → ∀ wa, wa < 3 → cart.mill (62 + y) (32 + x) pa wa = true := by
  decide +kernel
theorem barn_edge : ∀ y, y < 8 → ∀ pa, pa < 3 → cart.barn (118 + y) 58 pa = false := by decide +kernel
theorem cart_map : ∀ n, n < 18 → cart.isBarn n = true → cart.kind (n + 1) = 3 := by
  have : ∀ n, n < 18 → (!cart.isBarn n || cart.kind (n + 1) == 3) = true := by decide +kernel
  intro n h1 h2
  have := this n h1
  rw [h2] at this; simpa using this

theorem cart_tail : TailFacts cart := by
  refine ⟨?_, ?_, fun n h => cart_map n (by omega), by decide +kernel⟩
  · intro y x pa wa h1 h2 h3 h4 h5 h6
    have := mill_front (y - 62) (by omega) (x - 32) (by omega) pa h5 wa h6
    rwa [show 62 + (y - 62) = y by omega, show 32 + (x - 32) = x by omega] at this
  · intro y pa h
    by_cases hy : y ≤ 117
    · exact hy
    · exfalso
      have h' := h
      simp only [cart, worldOf, Bool.and_eq_true, decide_eq_true_iff] at h'
      have := barn_edge (y - 118) (by omega) pa (by omega)
      rw [show 118 + (y - 118) = y by omega, h] at this; cases this

/-- **Shortest input.**  A movie of 833 frames or fewer never finishes the game, however long one waits after its end;
`short913`, with 834 frames, finishes it.  (Reset may not be pressed in movie frame 0.) -/
theorem cart_length : (∀ m : Movie, (m.keys 0).reset = false → m.length ≤ 833 → ∀ n, ¬ Finished (run cart m.input n)) ∧
    (short913.keys 0).reset = false ∧ short913.length = 834 ∧ FinishesAt cart short913.input 913 :=
  ⟨fun m h0 hm n => length_bound cart cart_facts cart_goose cart_tail m h0 hm n, by decide +kernel, short913_length,
    short913_finishes⟩

end Barn
