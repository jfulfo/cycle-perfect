/-
  The statement about Tetris.

  The ROM is not in this repository.  It is identified by its SHA-1; see
  SPEC.md for what that does and does not mean.
-/
import GBLean.Movie
import GBLean.Sha1
namespace GB

/-- SHA-1 of the 32 KB Game Boy Tetris ROM (World, Rev 1) this is about -/
def tetrisSha1 : String := "74591cc9501af93873f9a5d3eb12da12c0723bbc"

/-- a 256-bit set with one element -/
def single (v : UInt8) : ByteArray :=
  (ByteArray.mk (Array.replicate 32 0)).set! (v >>> 3).toNat (1 <<< (v &&& 7))

/-- FFE1 is the game's own state number.  0 is "a piece is in play"; topping
out changes it to 1 (then 0D and 04, the game over screens). -/
def stateByte : UInt16 := 0xFFE1
/-- FFAB is 1 while the game is paused. -/
def pauseByte : UInt16 := 0xFFAB
/-- FF9C counts 1-6 through the flashing of completed rows and is 0 otherwise. -/
def flashByte : UInt16 := 0xFF9C

/-- What a movie must show for Tetris, whatever watches it brings itself. -/
def tetrisGoal : List Watch :=
  [⟨stateByte, false, single 0⟩, ⟨pauseByte, false, single 0⟩, ⟨flashByte, true, single 6⟩]

def checkTetris (rom : ByteArray) (fill : UInt8) (mv : Movie) : Bool :=
  sha1 rom == tetrisSha1 && check rom fill { mv with watches := tetrisGoal ++ mv.watches }

theorem single_has (v x : UInt8) (hv : v = 0 ∨ v = 6) (h : (single v).get! (x >>> 3).toNat >>> (x &&& 7) &&& 1 == 1) :
    x = v := by
  rcases hv with rfl | rfl <;> revert h <;> revert x <;> decide

/-- **Game Boy Tetris can be played for ever.**

If `checkTetris` accepts a movie, there is an infinite joypad stream such that
the console, running this ROM from power-on under that stream,

* never does anything the model does not cover;
* from some point on is never in any state but "a piece is in play", in
  particular never in a game over state, and is never paused;
* completes rows again and again, without end;
* and time does not stop. -/
theorem tetris_forever (rom : ByteArray) (fill : UInt8) (mv : Movie)
    (h : checkTetris rom fill mv = true) :
    ∃ u : Nat → UInt8,
      let c := play rom fill u
      (∀ n, (c n).1.bus.fault = 0) ∧
      (∃ N, ∀ n, N ≤ n → (c n).1.ram stateByte = 0 ∧ (c n).1.ram pauseByte = 0) ∧
      (∀ N, ∃ n, N ≤ n ∧ (c n).1.ram flashByte = 6) ∧
      (∀ F, ∃ n, F ≤ (c n).2) := by
  simp only [checkTetris, Bool.and_eq_true] at h
  obtain ⟨u, hu⟩ := check_sound _ _ _ h.2
  have mem : ∀ w ∈ tetrisGoal, w ∈ tetrisGoal ++ mv.watches := fun w hw => List.mem_append_left _ hw
  refine ⟨u, hu.modelled, ?_, ?_, hu.endless⟩
  · obtain ⟨N, hN⟩ := hu.endless (mv.pre.length + 1)
    refine ⟨N, fun n hn => ?_⟩
    have hc : mv.pre.length < (play rom fill u n).2 :=
      Nat.lt_of_lt_of_le hN (gameBoy.count_mono u _ N n hn)
    constructor
    · exact single_has 0 _ (Or.inl rfl)
        (hu.always n hc ⟨stateByte, false, single 0⟩ (mem _ (by simp [tetrisGoal])) rfl)
    · exact single_has 0 _ (Or.inl rfl)
        (hu.always n hc ⟨pauseByte, false, single 0⟩ (mem _ (by simp [tetrisGoal])) rfl)
  · intro N
    obtain ⟨n, h1, _, h3⟩ := hu.reached ⟨flashByte, true, single 6⟩ (mem _ (by simp [tetrisGoal])) rfl N
    exact ⟨n, h1, single_has 6 _ (Or.inr rfl) h3⟩

end GB
