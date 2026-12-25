import Cart.Code.Move
/-! # The logic: the ground scrolls, the next object, new geese (`$FA67` to `$F01B`) -/
namespace Barn.Code
open Barn Mach Mos Atari Sym

variable {K : Nat → Nat} {P : MS → Prop} {S : Barn.State} {i : Input} {v w : Nat}

def scrolls : List SState := eval_states% (go [0xFADD, 0xFB22] (zeroAt 0xFA67)).getD []
theorem scrolls_run : go [0xFADD, 0xFB22] (zeroAt 0xFA67) = some scrolls := by decide +kernel
def narrows : List SState := eval_states% (go [0xFB22] (at' 0xFADD)).getD []
theorem narrows_run : go [0xFB22] (at' 0xFADD) = some narrows := by decide +kernel
def launches : List SState := eval_states% (go [0xF01B] (zeroAt 0xFB22)).getD []
theorem launches_run : go [0xF01B] (zeroAt 0xFB22) = some launches := by decide +kernel

/-- `scroll` without the narrow copy that goes with a barn. -/
def slid (S : Barn.State) : Barn.State :=
  if 240 ≤ ((if S.wide = true then S.xb else S.x0) + 256 - S.dx) % 256 then
    spawn cart { S with xb := if S.wide = true then 0 else S.xb, x0 := 0 }
  else if S.wide = true then { S with xb := ((if S.wide = true then S.xb else S.x0) + 256 - S.dx) % 256 }
  else { S with x0 := ((if S.wide = true then S.xb else S.x0) + 256 - S.dx) % 256 }

theorem scroll_eq (S : Barn.State) :
    scroll cart S = if (slid S).wide = true then { slid S with x0 := narrowX (slid S).xb } else slid S := rfl

/-- The cells after the move, by cases: the object moved on, or the next one came. -/
def Slides (x kd wd : Nat) (dx n5F n68 n24 : Nat) (xb x0 idx hit wide : Nat) (w' : Bool) : Prop :=
  ((x + 256 - dx) % 256 < 240 ∧ idx = n24 ∧ wide = wd ∧ w' = decide (wd ≠ 0) ∧
    (wd ≠ 0 ∧ xb = (x + 256 - dx) % 256 ∧ x0 = n68 ∨ wd = 0 ∧ x0 = (x + 256 - dx) % 256 ∧ xb = n5F)) ∨
  (240 ≤ (x + 256 - dx) % 256 ∧ idx = (n24 + 1) % 64 ∧ hit / 128 = 0 ∧
    ((kd = 0 ∨ kd % 2 = 1) ∧ wide = 0 ∧ w' = false ∧ x0 = 159 ∧ (wd ≠ 0 ∧ xb = 0 ∨ wd = 0 ∧ xb = n5F) ∨
      ¬ (kd = 0 ∨ kd % 2 = 1) ∧ wide ≠ 0 ∧ w' = true ∧ xb = 183 ∧ x0 = 0))

theorem slid_abs {ram ram' : Nat → Nat} {w' : Bool} (A : Abs ram S) (e : ∀ i, memN (allBut [0x00, 0x24, 0x31, 0x5F, 0x68, 0x73]) i = true → ram' i = ram i)
    (h0 : ram' 0 = 0)
    (h : Slides (if S.wide = true then S.xb else S.x0) (cart.kind ((S.idx + 1) % 64)) (ram 0x73) S.dx S.xb S.x0 S.idx
      (ram' 0x5F) (ram' 0x68) (ram' 0x24) (ram' 0x31) (ram' 0x73) w')
    (hk : (((if S.wide = true then S.xb else S.x0) + 256 - S.dx) % 256 < 240) → ram' 0x31 = ram 0x31) :
    Abs ram' (slid S) ∧ (slid S).wide = w' := by
  have hw := A.wide
  unfold slid spawn
  rcases h with ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, ⟨a4, a5, a6, a7, a8⟩ | ⟨a4, a5, a6, a7, a8⟩⟩
  · rw [ite_eq_right (by omega)]
    have a9 := hk a1
    rcases a5 with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
    · have hw' : S.wide = true := by rw [hw]; simp [b1]
      rw [ite_eq_left hw']
      refine ⟨?_, by dsimp only; rw [a4, hw]⟩
      keep_abs A e but mode x0 xb wide idx hit
      · exact h0
      · exact b3
      · exact b2
      · dsimp only; rw [a3]; exact hw
      · exact a2
      · dsimp only; rw [a9]; exact A.hit
    · have hw' : S.wide = false := by rw [hw]; simp [b1]
      rw [ite_eq_right (by rw [hw']; exact Bool.false_ne_true)]
      refine ⟨?_, by dsimp only; rw [a4, hw]⟩
      keep_abs A e but mode x0 xb wide idx hit
      · exact h0
      · exact b2
      · exact b3
      · dsimp only; rw [a3]; exact hw
      · exact a2
      · dsimp only; rw [a9]; exact A.hit
  · rw [ite_eq_left a1]
    dsimp only
    rw [ite_eq_left a4]
    refine ⟨?_, a6.symm⟩
    keep_abs A e but mode x0 xb wide idx hit idxR
    · exact h0
    · exact a7
    · dsimp only
      rcases a8 with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · rw [ite_eq_left (by rw [hw]; simp [b1])]; exact b2
      · rw [ite_eq_right (by rw [hw]; simp [b1])]; exact b2
    · dsimp only; rw [a5]; rfl
    · exact a2
    · exact a3
    · dsimp only; omega
  · rw [ite_eq_left a1]
    dsimp only
    rw [ite_eq_right a4]
    refine ⟨?_, a6.symm⟩
    keep_abs A e but mode x0 xb wide idx hit idxR
    · exact h0
    · exact a8
    · exact a7
    · dsimp only; simp [a5]
    · exact a2
    · exact a3
    · dsimp only; omega

theorem slide_step {s : MS} (hs : SRel rom (env K s.ram) (at' 0xFA67) s) (hb : s.Bytes) (A : Abs s.ram S)
    (next1 : (slid S).wide = true → ∀ t, SRel rom (env K t.ram) (at' 0xFADD) t → t.Bytes → Abs t.ram (slid S) → Go K P t)
    (next2 : (slid S).wide = false → ∀ t, SRel rom (env K t.ram) (at' 0xFB22) t → t.Bytes → Abs t.ram (slid S) → Go K P t) : Then K P s := by
  have hs := at_zero hs A.mode
  have h1 := A.xb
  have h2 := A.x0
  have h3 := A.dx
  have h4 := A.idx
  have h5 := A.idxR
  have b1 := hb.ram 0x5F
  have b2 := hb.ram 0x68
  have b3 := hb.ram 0x58
  have hx : (s.ram 0x73 ≠ 0 ∧ (if S.wide = true then S.xb else S.x0) = S.xb) ∨ (s.ram 0x73 = 0 ∧ (if S.wide = true then S.xb else S.x0) = S.x0) := by
    rw [A.wide]
    by_cases h : s.ram 0x73 = 0
    · exact .inr ⟨h, by rw [h]; rfl⟩
    · exact .inl ⟨h, by simp [h]⟩
  have hk := kinds_run ((S.idx + 1) % 64) (by omega)
  have ek : (64512 + (S.idx + 1) % 256 % 64) % 4096 = (0xFC00 + (S.idx + 1) % 64) % 4096 := by omega
  have L := fun ram' w' e h0 h hk => slid_abs (ram' := ram') (w' := w') A e h0 h hk
  generalize (if S.wide = true then S.xb else S.x0) = x at hx L
  paths scrolls_run scrolls
  all_goals first
    | no_path
    | (path_to (at' 0xFADD) [0x00, 0x24, 0x31, 0x5F, 0x68, 0x73]
       old 0x24
       old 0x31
       old 0x5F
       old 0x68
       old 0x73
       try rw [h4, ek, hk] at hn
       try rw [h4, ek, hk] at hc
       have key := L t.ram true e (by omega) (by
         clear next1 next2 L hs ht hb hbt e u h1
         first
           | exact .inl ⟨by omega, by omega, by omega, by simp; omega, by omega⟩
           | exact .inr ⟨by omega, by omega, by omega, .inr ⟨by omega, by omega, rfl, by omega, by omega⟩⟩) (by omega)
       exact next1 key.2 t h1 hbt key.1)
    | (path_to (at' 0xFB22) [0x00, 0x24, 0x31, 0x5F, 0x68, 0x73]
       old 0x24
       old 0x31
       old 0x5F
       old 0x68
       old 0x73
       try rw [h4, ek, hk] at hn
       try rw [h4, ek, hk] at hc
       have key := L t.ram false e (by omega) (by
         clear next1 next2 L hs ht hb hbt e u h1
         first
           | exact .inl ⟨by omega, by omega, by omega, by simp; omega, by omega⟩
           | exact .inr ⟨by omega, by omega, by omega, .inl ⟨by omega, by omega, rfl, by omega, by omega⟩⟩) (by omega)
       exact next2 key.2 t h1 hbt key.1)

theorem narrow_step {s : MS} (hs : SRel rom (env K s.ram) (at' 0xFADD) s) (hb : s.Bytes) (A : Abs s.ram S)
    (next : ∀ t, SRel rom (env K t.ram) (at' 0xFB22) t → t.Bytes → Abs t.ram { S with x0 := narrowX S.xb } → Go K P t) : Then K P s := by
  have h1 := A.xb
  have b1 := hb.ram 0x5F
  paths narrows_run narrows
  all_goals first
    | no_path
    | (path_to (at' 0xFB22) [0x68]
       refine next t h1 hbt ?_
       keep_abs A e but x0
       · unfold narrowX; dsimp only; arith)

theorem scroll_step {s : MS} (hs : SRel rom (env K s.ram) (at' 0xFA67) s) (hb : s.Bytes) (A : Abs s.ram S)
    (next : ∀ t, SRel rom (env K t.ram) (at' 0xFB22) t → t.Bytes → Abs t.ram (scroll cart S) → Go K P t) : Then K P s := by
  rw [scroll_eq] at next
  refine slide_step hs hb A (fun hw t r b At => ?_) (fun hw t r b At => ?_) <;> rw [hw] at next
  · exact (narrow_step r b At next).go r rfl
  · exact next t r b At

theorem tab_launch : ∀ j, j < 16 → romByte rom ((0xFD17 + j) % 4096) = cart.gooseLaunch j := by decide +kernel

theorem launch_step (hK : Shows i K) {s : MS} (hs : SRel rom (env K s.ram) (at' 0xFB22) s) (hb : s.Bytes) (A : Abs s.ram S)
    (next : ∀ t, SRel rom (env K t.ram) (at' 0xF01B) t → t.Bytes → Abs t.ram (launch cart S i.rightA) → Go K P t) : Then K P s := by
  have hs := at_zero hs A.mode
  have h1 := A.vx
  have h2 := A.f
  have h3 := A.gi
  have h4 := A.gf
  have b3 := hb.ram 0x25
  have hr : (K 257 / 128 % 2 = 1 ∧ (if i.rightA = true then 32 else 64) = 32) ∨ (K 257 / 128 % 2 = 0 ∧ (if i.rightA = true then 32 else 64) = 64) := by
    have := hK.rightA; cases h : i.rightA <;> rw [h] at this
    · exact .inr ⟨this, rfl⟩
    · exact .inl ⟨this, rfl⟩
  unfold launch at next
  generalize (if i.rightA = true then 32 else 64) = m at hr next
  paths launches_run launches
  all_goals
    path_to (at' 0xF01B) [0x00, 0x25, 0x50]
    refine next t h1 hbt ?_
    first
      | (rw [ite_eq_right (by omega)]
         keep_abs A e but mode gf gi
         · omega
         · exact (u _ rfl rfl).trans h4
         · exact (u _ rfl rfl).trans h3)
      | (rw [ite_eq_left (by omega)]
         have hg : (if S.f % m = 0 then S.gi + 1 else S.gi) % 16 = t.ram 0x25 := by
           rcases hr with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;> subst q2 <;> arith
         dsimp only
         rw [hg]
         have hj := tab_launch (t.ram 0x25) (by omega)
         keep_abs A e but mode gf gi
         · omega
         · dsimp only
           rw [← hj, Nat.or_comm, ← h4]
           simp only [hc]
         · rfl)

end Barn.Code
