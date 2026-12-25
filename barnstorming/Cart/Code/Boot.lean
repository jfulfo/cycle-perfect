import Cart.Code.Scroll
/-! # Power-on (`$F000`) and Reset (`$F004` with X = `$A8`), up to the first picture -/
namespace Barn.Code
open Barn Mach Mos Atari Sym

variable {K : Nat → Nat} {P : MS → Prop} {S : Barn.State} {i : Input}

/-- A fresh game board. -/
def fresh (f pa wa left : Nat) (over : Bool) : Barn.State :=
  { powerOn with over := over, left := left, f := f, pa := pa, wa := wa, dc := 0, f1 := 0, f2 := 0 }

theorem reset_fresh (S : Barn.State) : resetState S = fresh S.f S.pa S.wa 10 false := rfl
/-- The picture that is drawn at power-on leads to `powerOn`. -/
theorem boot_draw : draw cart (fresh 0 0 0 0 true) = powerOn := by decide +kernel

/-- The cells of a fresh game that hold 0 (the four of the clock do so only after Reset). -/
def clean : List Nat :=
  [0x00, 0x24, 0x25, 0x28, 0x2A, 0x2B, 0x2C, 0x2D, 0x2E, 0x2F, 0x30, 0x31, 0x32, 0x33, 0x34,
   0x4F, 0x50, 0x52, 0x55, 0x56, 0x57, 0x58, 0x59, 0x5A, 0x5C, 0x5F, 0x61, 0x62, 0x63, 0x68, 0x69, 0x6A, 0x6B, 0x6E, 0x6F, 0x70, 0x71, 0x72, 0x73]
/-- The three type and three number cells of the lanes. -/
def clean2 : List Nat := [0x46, 0x47, 0x48]
def ones : List Nat := [0x43, 0x44, 0x45]

theorem fresh_lane {ram : Nat → Nat} {k : Nat} (h : ram (0x68 + k) = 0 ∧ ram (0x60 + k) = 0 ∧ ram (0x42 + k) = 1 ∧ ram (0x45 + k) = 0 ∧
    ram (0x6D + k) = 0 ∧ ram (0x31 + k) = 0 ∧ ram (0x2C + k) = 0) : LaneAbs ram k {} := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1, by rw [h2], h3, h4, h5, by rw [h6]; rfl, h7, by decide, .inl rfl, by decide, .inl rfl⟩

theorem fresh_abs {ram : Nat → Nat} {f pa wa left : Nat} {over : Bool} (hp : pa < 3) (hw : wa < 3) (hl : left ≤ 10)
    (h : ∀ i, i ∈ clean ++ clean2 → ram i = 0) (h1 : ∀ i, i ∈ ones → ram i = 1) (e1 : ram 1 = f) (e2 : ram 0x10 = pa) (e3 : ram 0x11 = wa)
    (e4 : ram 0x0F = 125) (e5 : over = decide (ram 0x51 ≠ 0)) (e6 : over = false → ram 0x53 = bcd left) (e7 : ram 2 ≠ 0)
    (e8 : over = false → ram 0x35 = 0 ∧ ram 0x36 = 0 ∧ ram 0x37 = 0 ∧ ram 0x38 = 0) :
    Abs ram (fresh f pa wa left over) := by
  have z : ∀ i, memN (clean ++ clean2) i = true → ram i = 0 := fun i hi => h i (memN_mem hi)
  have o : ∀ i, memN ones i = true → ram i = 1 := fun i hi => h1 i (memN_mem hi)
  constructor
  case seed => exact e7
  case f => exact e1
  case over => exact e5
  case time => intro h; obtain ⟨a, b, c, d⟩ := e8 h; rw [a, b, c, d]; rfl
  case y => exact e4
  case wide => rw [z 0x73 rfl]; rfl
  case hit => rw [z 0x31 rfl]; rfl
  case left => exact e6
  case leftR => exact hl
  case pa => exact e2
  case wa => exact e3
  case paR => exact hp
  case waR => exact hw
  case g1 => exact fresh_lane ⟨z _ rfl, z _ rfl, o _ rfl, z _ rfl, z _ rfl, z _ rfl, z _ rfl⟩
  case g2 => exact fresh_lane ⟨z _ rfl, z _ rfl, o _ rfl, z _ rfl, z _ rfl, z _ rfl, z _ rfl⟩
  case g3 => exact fresh_lane ⟨z _ rfl, z _ rfl, o _ rfl, z _ rfl, z _ rfl, z _ rfl, z _ rfl⟩
  all_goals first
    | exact z _ rfl
    | (unfold fresh powerOn; dsimp only; decide)

/-- Reset, or power-on. -/
def resetAt : SState := { at' 0xF004 with x := some (.lit 0xA8), cells := [(0, some (.lit 0))] }
def bootAt : SState := { at' 0xF000 with d := none, sp := none }
def clears : List SState := eval_states% (go [0xF01B] resetAt).getD []
theorem clears_run : go [0xF01B] resetAt = some clears := by decide +kernel
def boots : List SState := eval_states% (go [0xF01B] bootAt).getD []
theorem boots_run : go [0xF01B] bootAt = some boots := by decide +kernel

/-- Every cell but the frame counter and the two animation phases. -/
def most : List Nat := (List.range 128).filter fun i => !(Nat.beq i 1 || Nat.beq i 0x10 || Nat.beq i 0x11)

theorem clear_step {s : MS} (hs : SRel rom (env K s.ram) { at' 0xF004 with x := some (.lit 0xA8) } s) (hb : s.Bytes) (A : Abs s.ram S)
    (next : ∀ t, SRel rom (env K t.ram) (at' 0xF01B) t → t.Bytes → Abs t.ram (resetState S) → Go K P t) : Then K P s := by
  have hs : SRel rom (env K s.ram) resetAt s := by
    have r := hs.regs
    refine ⟨⟨r.a, r.x, r.y, r.sp, r.c, r.z, r.d, r.n, r.v⟩, hs.pc, fun i hi => ?_, hs.facts⟩
    have := hs.ram i hi
    show Rel rom _ (bif Nat.beq i 0 then some (.lit 0) else some (.cell i)) _
    cases e : Nat.beq i 0 with
    | true => rw [Nat.eq_of_beq_eq_true e, A.mode]; exact Rel.lit _
    | false => exact this
  have h2 := A.seed
  paths clears_run clears
  all_goals first
    | no_path
    | (path_to (at' 0xF01B) most
       refine next t h1 hbt ?_
       rw [reset_fresh]
       have f0 := (u 1 rfl rfl).trans A.f
       have f1 := (u 0x10 rfl rfl).trans A.pa
       have f3 := u 2 rfl rfl
       have f2 := (u 0x11 rfl rfl).trans A.wa
       clear hs hb ht hbt h1 u e next hn
       refine fresh_abs A.paR A.waR (by decide) ?_ ?_ f0 f1 f2 ?_ ?_ ?_ ?_ ?_
       · unfold clean clean2; simp only [List.cons_append, List.nil_append, List.forall_mem_cons, hc, true_and]; exact fun _ h => nomatch h
       · unfold ones; simp only [List.forall_mem_cons, hc, true_and]; exact fun _ h => nomatch h
       · simp only [hc]
       · simp only [hc]; rfl
       · intro _; simp only [hc]; rfl
       · omega
       · intro _; simp only [hc, true_and])

theorem boot_step {s : MS} (h : PowerOn rom s)
    (next : ∀ t, SRel rom (env K t.ram) (at' 0xF01B) t → t.Bytes → Abs t.ram (fresh 0 0 0 0 true) → Go K P t) : Then K P s := by
  have hb := h.1
  have hs : SRel rom (env K s.ram) bootAt s := by
    refine ⟨⟨Rel.none _, Rel.none _, Rel.none _, Rel.none _, Rel.none _, Rel.none _, Rel.none _, Rel.none _, Rel.none _⟩, ?_, fun i hi => ?_, ?_⟩
    · rw [h.2]; decide +kernel
    · intro e he; cases he; exact env_lt hi
    · intro e n hn; exact nomatch hn
  paths boots_run boots
  path_to (at' 0xF01B) (List.range 128)
  refine next t h1 hbt ?_
  clear hs hb ht hbt h1 u e next hn h
  refine fresh_abs (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · unfold clean clean2; simp only [List.cons_append, List.nil_append, List.forall_mem_cons, hc, true_and]; exact fun _ h => nomatch h
  · unfold ones; simp only [List.forall_mem_cons, hc, true_and]; exact fun _ h => nomatch h
  · simp only [hc]
  · simp only [hc]
  · simp only [hc]
  · simp only [hc]
  · simp only [hc]; rfl
  · intro h; cases h
  · simp only [hc]; decide
  · intro h; cases h

end Barn.Code
