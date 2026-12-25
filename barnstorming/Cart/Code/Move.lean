import Cart.Code.Carry
/-! # The logic: speed becomes movement (`$F9D8` to `$FA67`) -/
namespace Barn.Code
open Barn Mach Mos Atari Sym

variable {K : Nat → Nat} {P : MS → Prop} {S : Barn.State} {i : Input} {v w : Nat} {up down : Bool}

/-- Entry `k` of the loop over the two directions: 1 is horizontal, 0 vertical. -/
def moveAt (k : Nat) : SState := { at' 0xF9E0 with x := some (.lit k) }
def frozen : List SState := eval_states% (go [0xF9E0] (at' 0xF9D8)).getD []
theorem and_2 (a : Nat) : a &&& 2 = 2 * (a / 2 % 2) := by
  have h : ∀ b, b < 4 → b &&& 2 = 2 * (b / 2 % 2) := by decide
  have e : (a &&& 2) % 2 ^ 2 = a % 2 ^ 2 &&& 2 % 2 ^ 2 := Nat.and_mod_two_pow
  have l : a &&& 2 ≤ 2 := Nat.and_le_right
  have := h (a % 4) (by omega)
  change (a &&& 2) % 4 = a % 4 &&& 2 at e
  omega
theorem frozen_run : go [0xF9E0] (at' 0xF9D8) = some frozen := by decide +kernel
def acrosses : List SState := eval_states% (go [0xF9E0] (moveAt 1)).getD []
theorem acrosses_run : go [0xF9E0] (moveAt 1) = some acrosses := by decide +kernel
def ups : List SState := eval_states% (go [0xFA17] (moveAt 0)).getD []
theorem ups_run : go [0xFA17] (moveAt 0) = some ups := by decide +kernel
def heights : List SState := eval_states% (go [0xFA45] (at' 0xFA17)).getD []
theorem heights_run : go [0xFA45] (at' 0xFA17) = some heights := by decide +kernel
def farms : List SState := eval_states% (go [0xFA67] (at' 0xFA45)).getD []
theorem farms_run : go [0xFA67] (at' 0xFA45) = some farms := by decide +kernel

theorem gain_sub : ∀ x, x ≤ 37 → (x + (255 - x / 16) + 1) % 256 = x - x / 16 := by decide
theorem across_step (hv : Stick v up down) {s : MS} (hs : SRel rom (env K s.ram) (moveAt 1) s) (hb : s.Bytes) (A : Abs s.ram S) (hv4 : s.ram 4 = v)
    (h0 : S.tmr = 0)
    (next : ∀ t, SRel rom (env K t.ram) (moveAt 0) t → t.Bytes → Abs t.ram (moveX S (up || down)) → t.ram 4 = v → Go K P t) : Then K P s := by
  have q1 := A.vx
  have h2 := A.fx
  have h3 := A.vxR
  have h5 := A.fxR
  have h4 := stick_held hv
  rw [← hv4] at h4
  have ex : moveX S (up || down) = { S with dx := (gain S.vx (up || down) + S.fx) / 16, fx := (gain S.vx (up || down) + S.fx) % 16 } :=
    ite_eq_right (fun h => h h0)
  rw [ex] at next
  have hg : gain S.vx (up || down) = if v % 4 = 3 then S.vx else S.vx - S.vx / 16 := by
    rw [← hv4]; unfold gain
    cases hh : (up || down) with
    | true => rw [ite_eq_left rfl, ite_eq_right (fun h => by rw [hh] at h4; exact Bool.noConfusion (h4.mp h))]
    | false => rw [ite_eq_right Bool.false_ne_true, ite_eq_left (h4.mpr hh)]
  generalize gain S.vx (up || down) = g at hg next
  clear h4 ex hv
  subst hv4
  paths acrosses_run acrosses
  all_goals first
    | no_path
    | (path_to (moveAt 0) [0x58, 0x5A]
       simp only [Nat.div_div_eq_div_mul, Nat.reduceMul, q1, h2] at hn hc
       try rw [gain_sub _ (by omega)] at hn
       try rw [gain_sub _ (by omega)] at hc
       have hv' := u 4 rfl rfl
       refine next t h1 hbt ?_ hv'
       keep_abs A e but dx fx fxR
       · dsimp only; clear hs ht hb hbt u e next; split at hg <;> omega
       · dsimp only; clear hs ht hb hbt u e next; split at hg <;> omega
       · dsimp only; omega)

theorem freeze_step (hv : Stick v up down) {s : MS} (hs : SRel rom (env K s.ram) (at' 0xF9D8) s) (hb : s.Bytes) (A : Abs s.ram S) (hv4 : s.ram 4 = v)
    (next : ∀ t, SRel rom (env K t.ram) (moveAt 0) t → t.Bytes → Abs t.ram (moveX S (up || down)) → t.ram 4 = v → Go K P t) : Then K P s := by
  have h0 := A.tmr
  paths frozen_run frozen
  · path_to (moveAt 0) []
    refine next t h1 hbt ?_ ((u _ rfl rfl).trans hv4)
    rw [show moveX S (up || down) = S from ite_eq_left (by omega)]
    exact A.congr fun i hi => u i (by revert i; decide) (by revert i; decide)
  · path_to (moveAt 1) []
    exact (across_step hv h1 hbt (A.congr fun i hi => u i (by revert i; decide) (by revert i; decide)) ((u _ rfl rfl).trans hv4) (by omega) next).go h1 rfl

/-- The part of the vertical speed. -/
def lift (S : Barn.State) : Barn.State := { S with dy := (S.vy + S.fy) / 16, fy := (S.vy + S.fy) % 16 }
/-- The new height. -/
def level (S : Barn.State) (up down : Bool) : Nat :=
  min 125 (max 20 (if up = true then ((if down = true then S.y + S.dy else S.y) + 256 - S.dy) % 256 else if down = true then S.y + S.dy else S.y))

def levelled (S : Barn.State) (up down : Bool) : Barn.State := { S with y := level S up down }

theorem moveY_eq (S : Barn.State) (up down : Bool) :
    moveY S up down = if S.fin = true then lift S else levelled (lift S) up down := rfl

theorem lift_step {s : MS} (hs : SRel rom (env K s.ram) (moveAt 0) s) (hb : s.Bytes) (A : Abs s.ram S) (hv4 : s.ram 4 = v)
    (next : ∀ t, SRel rom (env K t.ram) (at' 0xFA17) t → t.Bytes → Abs t.ram (lift S) → t.ram 4 = v → Go K P t) : Then K P s := by
  have h1 := A.vy
  have h2 := A.fy
  have h3 := A.vyR
  have h5 := A.fyR
  paths ups_run ups
  all_goals
    path_to (at' 0xFA17) [0x57, 0x59]
    refine next t h1 hbt ?_ ((u _ rfl rfl).trans hv4)
    unfold lift
    keep_abs A e but dy fy fyR
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega

theorem level_step (hv : Stick v up down) {s : MS} (hs : SRel rom (env K s.ram) (at' 0xFA17) s) (hb : s.Bytes) (A : Abs s.ram S) (hv4 : s.ram 4 = v)
    (hy : S.dy ≤ 2)
    (next : ∀ t, SRel rom (env K t.ram) (at' 0xFA45) t → t.Bytes →
      Abs t.ram (if S.fin = true then S else levelled S up down) → Go K P t) : Then K P s := by
  have h1 := A.y
  have h2 := A.dy
  have h3 := A.yR
  have h4 := hv.up
  have h5 := hv.down
  have h6 := A.fin
  have key : S.fin = false → ∀ n, n = level S up down → n = min 125 (max 20 (if v % 2 = 0 then ((if v / 2 % 2 = 0 then S.y + S.dy else S.y) + 256 - S.dy) % 256
      else if v / 2 % 2 = 0 then S.y + S.dy else S.y)) := by
    intro _ n hn
    rw [hn]; unfold level
    rw [h4, h5]
    cases up <;> cases down <;> rfl
  subst hv4
  cases hf : S.fin <;> rw [hf] at h6 next key
  · rw [ite_eq_right Bool.false_ne_true] at next h6
    replace key := key rfl
    replace key := key _ rfl
    generalize hl : level S up down = n at key
    clear hv h4 h5
    paths heights_run heights
    all_goals first
      | (exfalso; have hn := ht.needs; sem at hn; simp only [and_2] at hn; clear key next hs ht hb hbt; omega)
      | (path_to (at' 0xFA45) [0x0F]
         try simp only [and_2] at hn
         refine next t h1 hbt ?_
         have hn : t.ram 0x0F = n ∧ n ≤ 125 := by
           clear hs ht hb hbt u e next A
           rcases Nat.mod_two_eq_zero_or_one (s.ram 4) with q1 | q1 <;> rcases Nat.mod_two_eq_zero_or_one (s.ram 4 / 2) with q2 | q2 <;>
             rw [q1, q2] at key <;> simp only [reduceIte, Nat.one_ne_zero] at key <;> omega
         unfold levelled
         rw [hl]
         keep_abs A e but y yR
         · exact hn.1
         · dsimp only; omega)
  · rw [ite_eq_left rfl] at next h6
    clear key h4 h5
    paths heights_run heights
    all_goals first
      | no_path
      | (path_to (at' 0xFA45) []
         exact next t h1 hbt (A.congr fun i hi => u i (by revert i; decide) (by revert i; decide)))

theorem farm_step {s : MS} (hs : SRel rom (env K s.ram) (at' 0xFA45) s) (hb : s.Bytes) (A : Abs s.ram S)
    (next : ∀ t, SRel rom (env K t.ram) (at' 0xFA67) t → t.Bytes → Abs t.ram S → Go K P t) : Then K P s := by
  paths farms_run farms
  all_goals
    obtain ⟨h1, -, -, e, u⟩ := path (τ := at' 0xFA67) [] ht rfl rfl rfl
    exact next t h1 hbt (A.congr fun i hi => u i (by revert i; decide) (by revert i; decide))

/-- Both directions. -/
theorem move_step (hv : Stick v up down) {s : MS} (hs : SRel rom (env K s.ram) (at' 0xF9D8) s) (hb : s.Bytes) (A : Abs s.ram S) (hv4 : s.ram 4 = v)
    (next : ∀ t, SRel rom (env K t.ram) (at' 0xFA67) t → t.Bytes → Abs t.ram (moveY (moveX S (up || down)) up down) → Go K P t) : Then K P s := by
  refine freeze_step hv hs hb A hv4 fun t1 r1 b1 A1 v1 => ?_
  refine (lift_step r1 b1 A1 v1 fun t2 r2 b2 A2 v2 => ?_).go r1 rfl
  refine (level_step hv r2 b2 A2 v2 ?_ fun t3 r3 b3 A3 => ?_).go r2 rfl
  · have a := A1.vyR; have b := A1.fyR; show (_ + _) / 16 ≤ 2; omega
  refine (farm_step r3 b3 A3 fun t4 r4 b4 A4 => ?_).go r3 rfl
  exact next t4 r4 b4 (moveY_eq _ _ _ ▸ A4)

end Barn.Code
