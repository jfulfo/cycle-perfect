import Cart.Code.Knock
/-! # The logic: the plane is carried by a goose it has hit (`$F999` to `$F9D8`) -/
namespace Barn.Code
open Barn Mach Mos Atari Sym

variable {K : Nat → Nat} {P : MS → Prop} {S : Barn.State} {i : Input} {v w : Nat}

def carryAt (k : Nat) : SState := { at' 0xF99B with x := some (.lit k) }
theorem carry_pass : closes rom mark (memN [0xF99B]) 100 (4 :: keep) [at' 0xF999] [carryAt 3] = true := by decide +kernel

/-- What `gooseHit` does to the four cells of a lane, and to the speed. -/
def Carried (g : Lane) (f2 : Nat) (x a h t vx x' a' h' t' vx' : Nat) : Prop :=
  (g.tmr ≠ 0 ∧ g.x ≠ 0 ∧ t' = g.tmr - 1 ∧ x' = g.x + 2 ∧ a' = f2 ∧ h' = 0 ∧ vx' = vx) ∨
  (g.tmr ≠ 0 ∧ g.x = 0 ∧ t' = g.tmr - 1 ∧ x' = x ∧ a' = a ∧ h' = h ∧ vx' = vx) ∨
  (g.tmr = 0 ∧ g.hit = true ∧ t' = 48 ∧ x' = x ∧ a' = a ∧ h' = h ∧ vx' = 16) ∨
  (g.tmr = 0 ∧ g.hit = false ∧ t' = t ∧ x' = x ∧ a' = a ∧ h' = h ∧ vx' = vx)

theorem carried {ram ram' : Nat → Nat} {k f2 vx vx' : Nat} {g : Lane} (A : LaneAbs ram k g) (hx : g.x ≤ 160)
    (e1 : ram' (0x60 + k) = ram (0x60 + k)) (e2 : ram' (0x42 + k) = ram (0x42 + k)) (e3 : ram' (0x45 + k) = ram (0x45 + k))
    (h : Carried g f2 (ram (0x68 + k)) (ram (0x6D + k)) (ram (0x31 + k)) (ram (0x2C + k)) vx
      (ram' (0x68 + k)) (ram' (0x6D + k)) (ram' (0x31 + k)) (ram' (0x2C + k)) vx') :
    LaneAbs ram' k (gooseHit f2 g).1 ∧ vx' = if (gooseHit f2 g).2 = true then 16 else vx := by
  have c : ram' (0x60 + k) % 16 = g.copy := by rw [e1]; exact A.copy
  have n := e2.trans A.num
  have ty := e3.trans A.typ
  unfold gooseHit
  rcases h with ⟨a1, a2, a3, a4, a5, a6, a7⟩ | ⟨a1, a2, a3, a4, a5, a6, a7⟩ | ⟨a1, a2, a3, a4, a5, a6, a7⟩ | ⟨a1, a2, a3, a4, a5, a6, a7⟩
  · rw [ite_eq_left a1, ite_eq_left a2]
    exact ⟨⟨a4, c, n, ty, a5, by rw [a6]; rfl, a3, by dsimp only; omega, A.copyR, A.numR, A.typR⟩, a7⟩
  · rw [ite_eq_left a1, ite_eq_right (fun h => h a2)]
    exact ⟨⟨a4.trans A.x, c, n, ty, a5.trans A.anim, by rw [a6]; exact A.hit, a3, A.xR, A.copyR, A.numR, A.typR⟩, a7⟩
  · rw [ite_eq_right (fun h => h a1), ite_eq_left a2]
    exact ⟨⟨a4.trans A.x, c, n, ty, a5.trans A.anim, by rw [a6]; exact A.hit, a3, A.xR, A.copyR, A.numR, A.typR⟩, a7⟩
  · rw [ite_eq_right (fun h => h a1), ite_eq_right (by rw [a2]; exact Bool.false_ne_true)]
    exact ⟨⟨a4.trans A.x, c, n, ty, a5.trans A.anim, by rw [a6]; exact A.hit, a3.trans A.tmr, A.xR, A.copyR, A.numR, A.typR⟩, a7⟩

def carry3 (S : Barn.State) : Barn.State :=
  { S with g3 := (gooseHit S.f2 S.g3).1, vx := if (gooseHit S.f2 S.g3).2 = true then 16 else S.vx }
def carries3 : List SState := eval_states% (go [0xF99B, 0xF9D8] (carryAt 3)).getD []
theorem carries3_run : go [0xF99B, 0xF9D8] (carryAt 3) = some carries3 := by decide +kernel

theorem carry3_abs {ram ram' : Nat → Nat} (A : Abs ram S) (hx : S.g3.x ≤ 160) (e : ∀ i, memN (allBut [107, 112, 52, 47, 86]) i = true → ram' i = ram i)
    (h : Carried S.g3 S.f2 (ram 107) (ram 112) (ram 52) (ram 47) (ram 86) (ram' 107) (ram' 112) (ram' 52) (ram' 47) (ram' 86)) : Abs ram' (carry3 S) := by
  have M := carried (k := 3) A.g3 hx (e _ rfl) (e _ rfl) (e _ rfl) h
  rw [A.vx] at M
  unfold carry3
  keep_abs A e but vx vxR g3
  · exact M.2
  · have := A.vxR; dsimp only; split <;> omega
  · exact M.1

theorem carry3_step {s : MS} (hs : SRel rom (env K s.ram) (carryAt 3) s) (hb : s.Bytes) (A : Abs s.ram S) (hv : s.ram 4 = v) (hx : S.g3.x ≤ 160)
    (next : ∀ t, SRel rom (env K t.ram) (carryAt 2) t → t.Bytes → Abs t.ram (carry3 S) → t.ram 4 = v → Go K P t) : Then K P s := by
  have h1 : s.ram 107 = S.g3.x := A.g3.x
  have h2 : s.ram 47 = S.g3.tmr := A.g3.tmr
  have h3 : s.ram 52 / 128 = S.g3.hit.toNat := A.g3.hit
  have h4 := A.f2
  have b1 := hb.ram 47
  have b2 := hb.ram 52
  have h5 : (S.g3.hit = true ∧ S.g3.hit.toNat = 1) ∨ (S.g3.hit = false ∧ S.g3.hit.toNat = 0) := by cases S.g3.hit <;> simp
  paths carries3_run carries3
  all_goals
    path_to (carryAt 2) [107, 112, 52, 47, 86]
    refine next t h1 hbt (carry3_abs A hx e ?_) ((u _ rfl rfl).trans hv)
    old 107
    old 112
    old 52
    old 47
    old 86
    clear h1 e u next hs ht hb hbt
    first
      | exact .inl ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      | exact .inr (.inl ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩)
      | exact .inr (.inr (.inl ⟨by omega, by rcases h5 with h | h; exact h.1; omega, by omega, by omega, by omega, by omega, by omega⟩))
      | exact .inr (.inr (.inr ⟨by omega, by rcases h5 with h | h; omega; exact h.1, by omega, by omega, by omega, by omega, by omega⟩))

def carry2 (S : Barn.State) : Barn.State :=
  { S with g2 := (gooseHit S.f2 S.g2).1, vx := if (gooseHit S.f2 S.g2).2 = true then 16 else S.vx }
def carries2 : List SState := eval_states% (go [0xF99B, 0xF9D8] (carryAt 2)).getD []
theorem carries2_run : go [0xF99B, 0xF9D8] (carryAt 2) = some carries2 := by decide +kernel

theorem carry2_abs {ram ram' : Nat → Nat} (A : Abs ram S) (hx : S.g2.x ≤ 160) (e : ∀ i, memN (allBut [106, 111, 51, 46, 86]) i = true → ram' i = ram i)
    (h : Carried S.g2 S.f2 (ram 106) (ram 111) (ram 51) (ram 46) (ram 86) (ram' 106) (ram' 111) (ram' 51) (ram' 46) (ram' 86)) : Abs ram' (carry2 S) := by
  have M := carried (k := 2) A.g2 hx (e _ rfl) (e _ rfl) (e _ rfl) h
  rw [A.vx] at M
  unfold carry2
  keep_abs A e but vx vxR g2
  · exact M.2
  · have := A.vxR; dsimp only; split <;> omega
  · exact M.1

theorem carry2_step {s : MS} (hs : SRel rom (env K s.ram) (carryAt 2) s) (hb : s.Bytes) (A : Abs s.ram S) (hv : s.ram 4 = v) (hx : S.g2.x ≤ 160)
    (next : ∀ t, SRel rom (env K t.ram) (carryAt 1) t → t.Bytes → Abs t.ram (carry2 S) → t.ram 4 = v → Go K P t) : Then K P s := by
  have h1 : s.ram 106 = S.g2.x := A.g2.x
  have h2 : s.ram 46 = S.g2.tmr := A.g2.tmr
  have h3 : s.ram 51 / 128 = S.g2.hit.toNat := A.g2.hit
  have h4 := A.f2
  have b1 := hb.ram 46
  have b2 := hb.ram 51
  have h5 : (S.g2.hit = true ∧ S.g2.hit.toNat = 1) ∨ (S.g2.hit = false ∧ S.g2.hit.toNat = 0) := by cases S.g2.hit <;> simp
  paths carries2_run carries2
  all_goals
    path_to (carryAt 1) [106, 111, 51, 46, 86]
    refine next t h1 hbt (carry2_abs A hx e ?_) ((u _ rfl rfl).trans hv)
    old 106
    old 111
    old 51
    old 46
    old 86
    clear h1 e u next hs ht hb hbt
    first
      | exact .inl ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      | exact .inr (.inl ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩)
      | exact .inr (.inr (.inl ⟨by omega, by rcases h5 with h | h; exact h.1; omega, by omega, by omega, by omega, by omega, by omega⟩))
      | exact .inr (.inr (.inr ⟨by omega, by rcases h5 with h | h; omega; exact h.1, by omega, by omega, by omega, by omega, by omega⟩))

def carry1 (S : Barn.State) : Barn.State :=
  { S with g1 := (gooseHit S.f2 S.g1).1, vx := if (gooseHit S.f2 S.g1).2 = true then 16 else S.vx }
def carries1 : List SState := eval_states% (go [0xF99B, 0xF9D8] (carryAt 1)).getD []
theorem carries1_run : go [0xF99B, 0xF9D8] (carryAt 1) = some carries1 := by decide +kernel

theorem carry1_abs {ram ram' : Nat → Nat} (A : Abs ram S) (hx : S.g1.x ≤ 160) (e : ∀ i, memN (allBut [105, 110, 50, 45, 86]) i = true → ram' i = ram i)
    (h : Carried S.g1 S.f2 (ram 105) (ram 110) (ram 50) (ram 45) (ram 86) (ram' 105) (ram' 110) (ram' 50) (ram' 45) (ram' 86)) : Abs ram' (carry1 S) := by
  have M := carried (k := 1) A.g1 hx (e _ rfl) (e _ rfl) (e _ rfl) h
  rw [A.vx] at M
  unfold carry1
  keep_abs A e but vx vxR g1
  · exact M.2
  · have := A.vxR; dsimp only; split <;> omega
  · exact M.1

theorem carry1_step {s : MS} (hs : SRel rom (env K s.ram) (carryAt 1) s) (hb : s.Bytes) (A : Abs s.ram S) (hv : s.ram 4 = v) (hx : S.g1.x ≤ 160)
    (next : ∀ t, SRel rom (env K t.ram) (at' 0xF9D8) t → t.Bytes → Abs t.ram (carry1 S) → t.ram 4 = v → Go K P t) : Then K P s := by
  have h1 : s.ram 105 = S.g1.x := A.g1.x
  have h2 : s.ram 45 = S.g1.tmr := A.g1.tmr
  have h3 : s.ram 50 / 128 = S.g1.hit.toNat := A.g1.hit
  have h4 := A.f2
  have b1 := hb.ram 45
  have b2 := hb.ram 50
  have h5 : (S.g1.hit = true ∧ S.g1.hit.toNat = 1) ∨ (S.g1.hit = false ∧ S.g1.hit.toNat = 0) := by cases S.g1.hit <;> simp
  paths carries1_run carries1
  all_goals
    path_to (at' 0xF9D8) [105, 110, 50, 45, 86]
    refine next t h1 hbt (carry1_abs A hx e ?_) ((u _ rfl rfl).trans hv)
    old 105
    old 110
    old 50
    old 45
    old 86
    clear h1 e u next hs ht hb hbt
    first
      | exact .inl ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      | exact .inr (.inl ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩)
      | exact .inr (.inr (.inl ⟨by omega, by rcases h5 with h | h; exact h.1; omega, by omega, by omega, by omega, by omega, by omega⟩))
      | exact .inr (.inr (.inr ⟨by omega, by rcases h5 with h | h; omega; exact h.1, by omega, by omega, by omega, by omega, by omega⟩))

theorem carry_eq (S : Barn.State) : carry1 (carry2 (carry3 S)) = geeseHits S := by
  unfold carry1 carry2 carry3 geeseHits
  dsimp only
  cases (gooseHit S.f2 S.g1).2 <;> cases (gooseHit S.f2 S.g2).2 <;> cases (gooseHit S.f2 S.g3).2 <;> rfl

theorem carry_step {s : MS} (hs : SRel rom (env K s.ram) (at' 0xF999) s) (hb : s.Bytes) (A : Abs s.ram S) (hv : s.ram 4 = v)
    (hx : S.g1.x ≤ 160 ∧ S.g2.x ≤ 160 ∧ S.g3.x ≤ 160)
    (next : ∀ t, SRel rom (env K t.ram) (at' 0xF9D8) t → t.Bytes → Abs t.ram (geeseHits S) → t.ram 4 = v → Go K P t) : Then K P s := by
  refine closes_after (chips_holds K) carry_pass (List.mem_singleton.mpr rfl) hs hb fun τ hτ t ht hbt ha => ?_
  cases List.mem_singleton.mp hτ
  refine (carry3_step ht hbt (A.congr fun i hi => ha i (List.mem_cons_of_mem _ hi)) ((ha 4 (List.mem_cons_self ..)).trans hv) hx.2.2 fun t2 r2 b2 A2 v2 => ?_).go ht rfl
  refine (carry2_step r2 b2 A2 v2 hx.2.1 fun t3 r3 b3 A3 v3 => ?_).go r2 rfl
  refine (carry1_step r3 b3 A3 v3 hx.1 fun t4 r4 b4 A4 v4 => ?_).go r3 rfl
  exact next t4 r4 b4 (carry_eq S ▸ A4) v4

end Barn.Code
