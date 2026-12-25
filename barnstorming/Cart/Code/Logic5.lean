import Cart.Code.Logic4
/-!
# The logic, fifth part: contact with buildings (`$F89B` to `$F999`)
-/
namespace Barn.Code
open Barn Mach Mos Atari Sym

variable {K : Nat → Nat} {P : MS → Prop} {S : Barn.State} {i : Input} {v w : Nat}

theorem bcd_dec : ∀ n, n ≤ 10 → n ≠ 0 → dsubVal (bcd n) 1 1 = bcd (n - 1) ∧ ((bcd n + (255 - 1) + 1) % 256 = 0 ↔ n = 1) := by decide +kernel
theorem bcd_zero : ∀ n, n ≤ 10 → (bcd n = 0 ↔ n = 0) := by decide +kernel

theorem knock_iff (S : Barn.State) (a : Bool) :
    newKnock cart S a = true ↔ S.hit = true ∧ (cart.kind S.idx % 2 = 1 ∨ 12 ≤ S.xb ∧ S.y < barnLimit a) := by
  simp [newKnock]

/-- A knock goes on or begins. -/
def struck (S : Barn.State) : Barn.State :=
  if S.tmr ≠ 0 then { S with tmr := S.tmr - 1 } else { S with kst := 255, fall := 70, tmr := 35 }
/-- No knock. -/
def passed (S : Barn.State) : Barn.State := if S.hit = true then touchBarn { S with kst := 255 } else { S with kst := 255 }

def bumps : List SState := eval_states% (go [0xF903, 0xF999] (at' 0xF89B)).getD []
theorem bumps_run : go [0xF903, 0xF999] (at' 0xF89B) = some bumps := by decide +kernel

theorem struck_abs {ram ram' : Nat → Nat} (A : Abs ram S) (e : ∀ i, memN (allBut [0x2A, 0x2B, 0x2C]) i = true → ram' i = ram i)
    (h : S.tmr ≠ 0 ∧ ram' 0x2C = S.tmr - 1 ∧ ram' 0x2A = ram 0x2A ∧ ram' 0x2B = ram 0x2B ∨
      S.tmr = 0 ∧ ram' 0x2C = 35 ∧ ram' 0x2A = 255 ∧ ram' 0x2B = 70) : Abs ram' (struck S) := by
  unfold struck
  rcases h with ⟨h, h1, h2, h3⟩ | ⟨h, h1, h2, h3⟩
  · rw [ite_eq_left h]
    keep_abs A e but tmr kst fall
    · exact h1
    · exact h2.trans A.kst
    · exact h3.trans A.fall
  · rw [ite_eq_right (fun hh => hh h)]
    keep_abs A e but tmr kst fall
    · exact h1
    · exact h2
    · exact h3

/-- What `touchBarn` does to the cells: cooldown, barns to go, end of the game. -/
theorem passed_abs {ram ram' : Nat → Nat} (A : Abs ram S) (e : ∀ i, memN (allBut [0x2A, 0x30, 0x52, 0x53]) i = true → ram' i = ram i)
    (hf : S.fin = false) (hl : ram 0x53 = bcd S.left) (h0 : ram' 0x2A = 255)
    (h : (S.hit = false ∨ S.cd ≠ 0) ∧ ram' 0x30 = ram 0x30 ∧ ram' 0x52 = ram 0x52 ∧ ram' 0x53 = ram 0x53 ∨
      S.hit = true ∧ S.cd = 0 ∧ ¬ (48 ≤ S.xb ∧ S.left ≠ 0) ∧ ram' 0x30 = ram 0x30 ∧ ram' 0x52 = 80 ∧ ram' 0x53 = ram 0x53 ∨
      S.hit = true ∧ S.cd = 0 ∧ 48 ≤ S.xb ∧ S.left ≠ 0 ∧ ram' 0x52 = 80 ∧ ram' 0x53 = dsubVal (ram 0x53) 1 1 ∧
        (S.left = 1 ∧ ram' 0x30 = 255 ∨ S.left ≠ 1 ∧ ram' 0x30 = ram 0x30)) : Abs ram' (passed S) := by
  unfold passed touchBarn
  rcases h with ⟨h, h1, h2, h3⟩ | ⟨h, h', h'', h1, h2, h3⟩ | ⟨h, h', g1, g2, h2, h3, h1⟩
  · have : (if S.hit = true then touchBarn { S with kst := 255 } else { S with kst := 255 }) = { S with kst := 255 } := by
      rcases h with h | h
      · rw [h, ite_eq_right Bool.false_ne_true]
      · have : touchBarn { S with kst := 255 } = { S with kst := 255 } := ite_eq_right h
        rw [this]; split <;> rfl
    unfold touchBarn at this
    rw [this]
    keep_abs A e but fin kst cd left
    · exact h1.trans A.fin
    · exact h0
    · exact h2.trans A.cd
    · intro _; exact h3.trans hl
  · rw [ite_eq_left h, ite_eq_left h', ite_eq_right h'']
    keep_abs A e but fin kst cd left
    · exact h1.trans A.fin
    · exact h0
    · exact h2
    · intro _; exact h3.trans hl
  · rw [ite_eq_left h, ite_eq_left h', ite_eq_left ⟨g1, g2⟩]
    have hr := A.leftR
    keep_abs A e but fin kst cd left leftR
    · dsimp only
      rcases h1 with ⟨a, b⟩ | ⟨a, b⟩
      · rw [b, a]; simp
      · rw [b, A.fin, hf]; simp [a]
    · exact h0
    · exact h2
    · intro _; dsimp only; rw [h3, hl]; exact (bcd_dec _ hr g2).1
    · dsimp only; omega

set_option maxHeartbeats 800000 in
theorem bump_step (hK : Shows i K) {s : MS} (hs : SRel rom (env K s.ram) (at' 0xF89B) s) (hb : s.Bytes) (A : Abs s.ram S) (hv : Side v w s.ram)
    (hf : S.fin = false) (hw : w = bcd S.left) (hk : s.ram 0x75 = cart.kind S.idx)
    (next1 : S.tmr ≠ 0 ∨ S.tmr = 0 ∧ newKnock cart S i.leftA = true → ∀ t, SRel rom (env K t.ram) (at' 0xF903) t → t.Bytes → Abs t.ram (struck S) →
      t.ram 4 = v → t.ram 0x75 = cart.kind S.idx → Go K P t)
    (next2 : S.tmr = 0 → newKnock cart S i.leftA = false → ∀ t, SRel rom (env K t.ram) (at' 0xF999) t → t.Bytes → Abs t.ram (passed S) →
      t.ram 4 = v → Go K P t) : Then K P s := by
  have hl : s.ram 0x53 = bcd S.left := hv.left.trans hw
  have a1 := A.tmr
  have a2 := A.hit
  have a3 := A.xb
  have a4 := A.y
  have a5 := A.cd
  have a6 := A.leftR
  have a7 : s.ram 0x30 = 0 := by have := A.fin; rw [hf] at this; exact this
  have a8 : s.ram 0x53 = 0 ↔ S.left = 0 := by rw [hl]; exact bcd_zero _ a6
  have a9 : S.left ≠ 0 → ((s.ram 0x53 + (255 - 1) + 1) % 256 = 0 ↔ S.left = 1) := by rw [hl]; exact fun h => (bcd_dec _ a6 h).2
  have b1 := hb.ram 0x2C
  have b2 := hb.ram 0x31
  have b3 := hb.ram 0x5F
  have b4 := hb.ram 0x0F
  have c1 : (K 257 / 64 % 2 = 1 ∧ barnLimit i.leftA = 121) ∨ (K 257 / 64 % 2 = 0 ∧ barnLimit i.leftA = 100) := by
    have := hK.leftA; cases h : i.leftA <;> rw [h] at this
    · exact .inr ⟨this, rfl⟩
    · exact .inl ⟨this, rfl⟩
  have c2 : (S.hit = true ∧ S.hit.toNat = 1) ∨ (S.hit = false ∧ S.hit.toNat = 0) := by cases S.hit <;> simp
  have kn := knock_iff S i.leftA
  generalize cart.kind S.idx = kd at hk kn next1
  generalize barnLimit i.leftA = lim at c1 kn
  paths bumps_run bumps
  all_goals
    have hn := ht.needs
    sem at hn
    first
      | (exfalso; omega)
      | (obtain ⟨h1, -, hc, e, u⟩ := path (τ := at' 0xF903) [0x2A, 0x2B, 0x2C] ht rfl rfl rfl
         sem at hc
         old 0x2A
         old 0x2B
         refine next1 ?_ t h1 hbt (struck_abs A e ?_) ((u _ rfl rfl).trans hv.stick) ((u _ rfl rfl).trans hk)
         · first
             | exact .inl (by omega)
             | exact .inr ⟨by omega, kn.mpr ⟨by rcases c2 with h | h; exact h.1; omega, by omega⟩⟩
         · first
             | exact .inl ⟨by omega, by omega, by omega, by omega⟩
             | exact .inr ⟨by omega, by omega, by omega, by omega⟩)
      | (obtain ⟨h1, -, hc, e, u⟩ := path (τ := at' 0xF999) [0x2A, 0x30, 0x52, 0x53] ht rfl rfl rfl
         sem at hc
         old 0x30
         old 0x52
         old 0x53
         refine next2 (by omega) ?_ t h1 hbt (passed_abs A e hf hl (by omega) ?_) ((u _ rfl rfl).trans hv.stick)
         · cases hh : newKnock cart S i.leftA with
           | false => rfl
           | true =>
             exfalso
             have q := kn.mp hh
             have q1 : S.hit.toNat = 1 := by rw [q.1]; rfl
             have q2 := q.2
             omega
         · first
             | (left; refine ⟨?_, by omega, by omega, by omega⟩
                first
                  | exact .inr (by omega)
                  | (left; rcases c2 with h | h; omega; exact h.1))
             | (right; left; exact ⟨by rcases c2 with h | h; exact h.1; omega, by omega, by omega, by omega, by omega, by omega⟩)
             | (right; right
                have hl0 : S.left ≠ 0 := by omega
                have a9 := a9 hl0
                exact ⟨by rcases c2 with h | h; exact h.1; omega, by omega, by omega, hl0, by omega, by omega, by omega⟩))

end Barn.Code
