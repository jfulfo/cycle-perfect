import Cart.Code.Lane3
import Cart.Code.Lane2
import Cart.Code.Lane1
/-!
# The logic, fourth part: geese, propeller, timers (`$F756` to `$F89B`)
-/
namespace Barn.Code
open Barn Mach Mos Atari Sym

variable {K : Nat → Nat} {P : MS → Prop} {S : Barn.State} {i : Input} {v w : Nat}

/-- A program point at which cell 0, the game mode, is known to be 0. -/
def zeroAt (pc : Nat) : SState := { at' pc with cells := [(0, some (.lit 0))] }

theorem at_zero {ρ : Nat → Nat} {pc : Nat} {t : MS} (h : SRel rom ρ (at' pc) t) (h0 : t.ram 0 = 0) : SRel rom ρ (zeroAt pc) t := by
  have r := h.regs
  refine ⟨⟨r.a, r.x, r.y, r.sp, r.c, r.z, r.d, r.n, r.v⟩, h.pc, fun i hi => ?_, h.facts⟩
  have := h.ram i hi
  show Rel rom ρ (bif Nat.beq i 0 then some (.lit 0) else some (.cell i)) _
  cases e : Nat.beq i 0 with
  | true => rw [Nat.eq_of_beq_eq_true e, h0]; exact Rel.lit _
  | false => exact this

/-! ### Geese -/

def loads : List SState := eval_states% (go [0xF75B] (zeroAt 0xF756)).getD []
theorem loads_run : go [0xF75B] (zeroAt 0xF756) = some loads := by decide +kernel

theorem lane1_same (S : Barn.State) (G : Nat) : (lane1 S G).f = S.f ∧ (lane1 S G).f1 = S.f1 ∧ (lane1 S G).over = S.over ∧ (lane1 S G).g2 = S.g2 ∧
    (lane1 S G).g3 = S.g3 := by unfold lane1; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem lane2_dx (S : Barn.State) (G : Nat) : (lane2 S G).dx = S.dx ∧ (lane2 S G).g1 = S.g1 := by unfold lane2; split <;> exact ⟨rfl, rfl⟩
theorem lane3_dx (S : Barn.State) (G : Nat) : (lane3 S G).dx = S.dx ∧ (lane3 S G).g1 = S.g1 ∧ (lane3 S G).g2 = S.g2 := by
  unfold lane3; split <;> exact ⟨rfl, rfl, rfl⟩

theorem geese_step {s : MS} (hs : SRel rom (env K s.ram) (at' 0xF756) s) (hb : s.Bytes) (A : Abs s.ram S) (hv : Side v w s.ram)
    (next : ∀ t, SRel rom (env K t.ram) (at' 0xF7E7) t → t.Bytes → Abs t.ram (fliesOn S) → Side v w t.ram → Go K P t) : Then K P s := by
  have hs := at_zero hs A.mode
  have hgf := A.gf
  paths loads_run loads
  path_to (laneAt 3) [0x00]
  have ha := ht.regs.a _ rfl
  sem at ha
  have At : Abs t.ram S := A.congr' (fun i hi => if h : i = 0 then by subst h; rw [A.mode]; omega else u i (by revert i; decide) (by revert i; decide))
    (fun k hk => by rw [u (0x60 + k) (by revert k; decide) (by revert k; decide)])
  have ea : t.cpu.a = S.gf := by omega
  have r1 := name_a (K := K) h1 rfl fun i hi => env_lt hi
  refine (lane3_step r1 hbt At (hv.of (u _ rfl rfl) (u _ rfl rfl)) fun t2 r2 b2 A2 a2 v2 => ?_).go r1 rfl
  refine (lane2_step r2 b2 A2 v2 fun t3 r3 b3 A3 a3 v3 => ?_).go r2 rfl
  refine (lane1_step r3 b3 A3 v3 fun t4 r4 b4 A4 a4 v4 => ?_).go r3 rfl
  rw [a3, a2, ea] at A4
  exact next t4 r4 b4 A4 v4

/-! ### Propeller and windmill -/

def spins : List SState := eval_states% (go [0xF80C, 0xF827] (at' 0xF7E7)).getD []
theorem spins_run : go [0xF80C, 0xF827] (at' 0xF7E7) = some spins := by decide +kernel
def turns : List SState := eval_states% (go [0xF827] (at' 0xF80C)).getD []
theorem turns_run : go [0xF827] (at' 0xF80C) = some turns := by decide +kernel
def timers : List SState := eval_states% (go [0xF835] (at' 0xF827)).getD []
theorem timers_run : go [0xF835] (at' 0xF827) = some timers := by decide +kernel
def poses : List SState := eval_states% (go [0xF83E] (at' 0xF835)).getD []
theorem poses_run : go [0xF83E] (at' 0xF835) = some poses := by decide +kernel

/-- The propeller. -/
def spin (S : Barn.State) (b : Bool) : Barn.State :=
  { S with pa := if S.f % 2 = 0 ∧ (b = true ∨ S.f % 4 = 0) then (if 2 ≤ S.pa then 0 else S.pa + 1) else S.pa }
/-- The windmill. -/
def turn (S : Barn.State) : Barn.State := { S with wa := if S.f % 4 = 0 then (if 2 ≤ S.wa then 0 else S.wa + 1) else S.wa }
/-- Two counters run down. -/
def countDown (S : Barn.State) : Barn.State := { S with fall := S.fall - 1, cd := S.cd - 1 }
/-- The geese show the present picture. -/
def pose (S : Barn.State) : Barn.State :=
  { S with g1 := { S.g1 with anim := S.f1 }, g2 := { S.g2 with anim := S.f1 }, g3 := { S.g3 with anim := S.f1 } }

theorem spin_step (hK : Shows i K) {s : MS} (hs : SRel rom (env K s.ram) (at' 0xF7E7) s) (hb : s.Bytes) (A : Abs s.ram S) (hv : Side v w s.ram)
    (next1 : S.over = true → ∀ t, SRel rom (env K t.ram) (at' 0xF827) t → t.Bytes → Abs t.ram S → Side v w t.ram → Go K P t)
    (next2 : S.over = false → ∀ t, SRel rom (env K t.ram) (at' 0xF80C) t → t.Bytes → Abs t.ram (spin S i.button) → Side v w t.ram → Go K P t) :
    Then K P s := by
  have h1 := A.f
  have h2 := A.pa
  have h3 := A.paR
  have h4 := hK.button
  rcases A.over' with ⟨ho, h5⟩ | ⟨ho, h5⟩ <;> cases hbt' : i.button <;> rw [hbt'] at h4 <;>
    simp only [Bool.toNat_true, Bool.toNat_false, Bool.not_true, Bool.not_false] at h4
  all_goals
    paths spins_run spins
    all_goals first
      | no_path
      | (path_to (at' 0xF827) []
         exact next1 ho t h1 hbt (A.congr fun i hi => u i (by revert i; decide) (by revert i; decide)) (hv.of (u _ rfl rfl) (u _ rfl rfl)))
      | (path_to (at' 0xF80C) [0x10]
         refine next2 ho t h1 hbt ?_ (hv.of (u _ rfl rfl) (u _ rfl rfl))
         old 0x10
         rw [hbt']
         unfold spin
         keep_abs A e but pa paR
         · dsimp only; simp only [Bool.false_eq_true, false_or, true_or, and_true]; arith
         · dsimp only; simp only [Bool.false_eq_true, false_or, true_or, and_true]; arith)

theorem turn_step {s : MS} (hs : SRel rom (env K s.ram) (at' 0xF80C) s) (hb : s.Bytes) (A : Abs s.ram S) (hv : Side v w s.ram)
    (next : ∀ t, SRel rom (env K t.ram) (at' 0xF827) t → t.Bytes → Abs t.ram (turn S) → Side v w t.ram → Go K P t) : Then K P s := by
  have h1 := A.f
  have h2 := A.wa
  have h3 := A.waR
  paths turns_run turns
  all_goals
    path_to (at' 0xF827) [0x11]
    refine next t h1 hbt ?_ (hv.of (u _ rfl rfl) (u _ rfl rfl))
    old 0x11
    unfold turn
    keep_abs A e but wa waR
    · dsimp only; arith
    · dsimp only; arith

theorem timer_step {s : MS} (hs : SRel rom (env K s.ram) (at' 0xF827) s) (hb : s.Bytes) (A : Abs s.ram S) (hv : Side v w s.ram)
    (next : ∀ t, SRel rom (env K t.ram) (at' 0xF835) t → t.Bytes → Abs t.ram (countDown S) → Side v w t.ram → Go K P t) : Then K P s := by
  have h1 := A.fall
  have h2 := A.cd
  have b1 := hb.ram 0x2B
  have b2 := hb.ram 0x52
  paths timers_run timers
  all_goals
    path_to (at' 0xF835) [0x2B, 0x52]
    refine next t h1 hbt ?_ (hv.of (u _ rfl rfl) (u _ rfl rfl))
    old 0x2B
    old 0x52
    unfold countDown
    keep_abs A e but fall cd
    · dsimp only; omega
    · dsimp only; omega

theorem pose_step {s : MS} (hs : SRel rom (env K s.ram) (at' 0xF835) s) (hb : s.Bytes) (A : Abs s.ram S) (hv : Side v w s.ram)
    (next : ∀ t, SRel rom (env K t.ram) (at' 0xF83E) t → t.Bytes → Abs t.ram (pose S) → Side v w t.ram → Go K P t) : Then K P s := by
  have h1 := A.f1
  paths poses_run poses
  path_to (at' 0xF83E) [0x6E, 0x6F, 0x70]
  refine next t h1 hbt ?_ (hv.of (u _ rfl rfl) (u _ rfl rfl))
  unfold pose
  keep_abs A e but g1 g2 g3
  · exact ⟨(e _ rfl).trans A.g1.x, by rw [e _ rfl]; exact A.g1.copy, (e _ rfl).trans A.g1.num, (e _ rfl).trans A.g1.typ, by show t.ram 0x6E = _; dsimp only; omega,
      by rw [e _ rfl]; exact A.g1.hit, (e _ rfl).trans A.g1.tmr, A.g1.xR, A.g1.copyR, A.g1.numR, A.g1.typR⟩
  · exact ⟨(e _ rfl).trans A.g2.x, by rw [e _ rfl]; exact A.g2.copy, (e _ rfl).trans A.g2.num, (e _ rfl).trans A.g2.typ, by show t.ram 0x6F = _; dsimp only; omega,
      by rw [e _ rfl]; exact A.g2.hit, (e _ rfl).trans A.g2.tmr, A.g2.xR, A.g2.copyR, A.g2.numR, A.g2.typR⟩
  · exact ⟨(e _ rfl).trans A.g3.x, by rw [e _ rfl]; exact A.g3.copy, (e _ rfl).trans A.g3.num, (e _ rfl).trans A.g3.typ, by show t.ram 0x70 = _; dsimp only; omega,
      by rw [e _ rfl]; exact A.g3.hit, (e _ rfl).trans A.g3.tmr, A.g3.xR, A.g3.copyR, A.g3.numR, A.g3.typR⟩

/-! ### Sounds, and the kind of the present object -/

theorem hum_pass : closes rom mark (memN [0xF867]) 200 (4 :: keep) [at' 0xF83E] [at' 0xF867] = true := by decide +kernel

theorem kinds_run : ∀ j, j < 64 → romByte rom ((0xFC00 + j) % 4096) = cart.kind j := by decide +kernel

def reads : List SState := eval_states% (go [0xF878] (zeroAt 0xF867)).getD []
theorem reads_run : go [0xF878] (zeroAt 0xF867) = some reads := by decide +kernel

theorem kind_step {s : MS} (hs : SRel rom (env K s.ram) (at' 0xF867) s) (hb : s.Bytes) (A : Abs s.ram S) (hv : Side v w s.ram)
    (next : ∀ t, SRel rom (env K t.ram) (at' 0xF878) t → t.Bytes → Abs t.ram S → Side v w t.ram → t.ram 0x75 = cart.kind S.idx → Go K P t) :
    Then K P s := by
  have hs := at_zero hs A.mode
  have h1 := A.idx
  paths reads_run reads
  path_to (at' 0xF878) [0x00]
  refine next t h1 hbt (A.congr' (fun i hi => if h : i = 0 then by subst h; rw [A.mode]; omega else u i (by revert i; decide) (by revert i; decide))
    (fun k hk => by rw [u (0x60 + k) (by revert k; decide) (by revert k; decide)])) (hv.of (u _ rfl rfl) (u _ rfl rfl)) ?_
  rw [← kinds_run _ A.idxR, ← A.idx]
  simp only [hc]

theorem blade_pass : closes rom mark (memN [0xF89B]) 200 (4 :: 0x75 :: keep) [at' 0xF878] [at' 0xF89B] = true := by decide +kernel

end Barn.Code
