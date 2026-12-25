import Cart.Code.Logic1
import Cart.Code.Clock
/-!
# The logic, second part: clock and speed (`$F689` to `$F756`)
-/
namespace Barn.Code
open Barn Mach Mos Atari Sym

variable {K : Nat → Nat} {P : MS → Prop} {S : Barn.State} {i : Input} {v w : Nat}

def ticks : List SState := eval_states% (go [0xF6F3, 0xF756] (at' 0xF689)).getD []
theorem ticks_run : go [0xF6F3, 0xF756] (at' 0xF689) = some ticks := by decide +kernel
def speeds : List SState := eval_states% (go [0xF72A] (at' 0xF6F3)).getD []
theorem speeds_run : go [0xF72A] (at' 0xF6F3) = some speeds := by decide +kernel
def climbs : List SState := eval_states% (go [0xF756] (at' 0xF738)).getD []
theorem climbs_run : go [0xF756] (at' 0xF738) = some climbs := by decide +kernel

theorem tick_step {s : MS} (hs : SRel rom (env K s.ram) (at' 0xF689) s) (hb : s.Bytes) (A : Abs s.ram S)
    (hv : Side v w s.ram) (hf : S.fin = false) (ho : S.over = false)
    (next1 : S.time = timeLimit → ∀ t, SRel rom (env K t.ram) (at' 0xF756) t → t.Bytes → Abs t.ram { S with over := true } → Side v w t.ram → Go K P t)
    (next2 : S.time < timeLimit → ∀ t, SRel rom (env K t.ram) (at' 0xF6F3) t → t.Bytes → Abs t.ram { S with time := S.time + 1 } → Side v w t.ram → Go K P t) :
    Then K P s := by
  have h0 : s.ram 0x30 = 0 := by have := A.fin; rw [hf] at this; exact this
  have h2 : s.ram 0x51 = 0 := by rcases A.over' with h | h; exact h.2; rw [ho] at h; cases h.1
  have h3 := A.time ho
  have h4 := clock_five A.timeR
  have h5 := A.timeR
  paths ticks_run ticks
  all_goals try no_path
  · path_to (at' 0xF756) [0x51]
    refine next1 (h4.mp (by rw [← h3]; show s.ram 0x35 = 5; have := hb.ram 0x35; omega)) t h1 hbt ?_ (hv.of (u _ rfl rfl) (u _ rfl rfl))
    keep_abs A e but over time left
    · have e' : t.ram 0x51 ≠ 0 := by omega
      simp [e']
    · intro h; cases h
    · intro h; cases h
  all_goals
    path_to (at' 0xF6F3) [0x35, 0x36, 0x37, 0x38]
    have hl : S.time < timeLimit := by
      have : S.time ≠ timeLimit := fun h => by have := h4.mpr h; rw [← h3] at this; omega
      omega
    refine next2 hl t h1 hbt ?_ (hv.of (u _ rfl rfl) (u _ rfl rfl))
    keep_abs A e but time timeR
    · intro _
      show _ = tickClock (clock S.time)
      rw [← h3]
      unfold tickClock
      dsimp only
      first
        | (rw [ite_eq_left (by have := hn; omega)]; have := u 0x35 rfl rfl; rw [this, hc.1, hc.2.1, hc.2.2])
        | (rw [ite_eq_right (by have := hn; omega), hc.1, hc.2.1, hc.2.2.1, hc.2.2.2])
    · exact hl

theorem speed_step (hK : Shows i K) {s : MS} (hs : SRel rom (env K s.ram) (at' 0xF6F3) s) (hb : s.Bytes) (A : Abs s.ram S)
    (hv : Side v w s.ram)
    (next : ∀ t, SRel rom (env K t.ram) (at' 0xF72A) t → t.Bytes → Abs t.ram { S with vx := speedX S.f S.vx i.button } → Side v w t.ram → Go K P t) :
    Then K P s := by
  have h1 := A.f
  have h2 := A.vx
  have h3 := A.vxR
  have h4 := hK.button
  cases hbt' : i.button <;> rw [hbt'] at h4 <;> simp only [Bool.toNat_true, Bool.toNat_false, Bool.not_true, Bool.not_false] at h4
  all_goals
    paths speeds_run speeds
    all_goals first
      | no_path
      | (path_to (at' 0xF72A) [0x56]
         refine next t h1 hbt ?_ (hv.of (u _ rfl rfl) (u _ rfl rfl))
         old 0x56
         have : t.ram 0x56 = speedX S.f S.vx i.button ∧ speedX S.f S.vx i.button ≤ 37 := by
           rw [hbt']; unfold speedX; arith
         keep_abs A e but vx vxR
         · exact this.1
         · exact this.2)

theorem speed_pass : closes rom mark (memN [0xF738]) 100 (4 :: keep) [at' 0xF72A] [at' 0xF738] = true := by decide +kernel

theorem stick_held {up down : Bool} (h : Stick v up down) : v % 4 = 3 ↔ (up || down) = false := by
  have h1 := h.up
  have h2 := h.down
  cases up <;> cases down <;> simp only [Bool.toNat_true, Bool.toNat_false, Bool.not_true, Bool.not_false] at h1 h2 <;> simp <;> omega

theorem climb_step {up down : Bool} (hv : Stick v up down) {s : MS} (hs : SRel rom (env K s.ram) (at' 0xF738) s) (hb : s.Bytes)
    (A : Abs s.ram S) (hv4 : Side v w s.ram)
    (next : ∀ t, SRel rom (env K t.ram) (at' 0xF756) t → t.Bytes → Abs t.ram { S with vy := speedY S.f S.vy (up || down) } → Side v w t.ram → Go K P t) :
    Then K P s := by
  have h1 := A.f
  have h2 := A.vy
  have h3 := A.vyR
  have h4 := stick_held hv
  rw [← hv4.stick] at h4
  generalize (up || down) = held at h4 next
  cases held <;> simp only [iff_true, Bool.true_eq_false, iff_false] at h4
  all_goals
    paths climbs_run climbs
    all_goals first
      | no_path
      | (path_to (at' 0xF756) [0x55]
         refine next t h1 hbt ?_ (hv4.of (u _ rfl rfl) (u _ rfl rfl))
         old 0x55
         keep_abs A e but vy vyR
         · unfold speedY; arith
         · unfold speedY; arith)

end Barn.Code
