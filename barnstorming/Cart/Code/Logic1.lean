import Cart.Code.Picture
/-!
# The logic, first part: keys, start of a game, clock and speed (`$F5EA` to `$F756`)
-/
namespace Barn.Code
open Barn Mach Mos Atari Sym

variable {K : Nat → Nat} {P : MS → Prop} {S : Barn.State} {i : Input}

set_option hygiene false in
/-- One goal for each path of the symbolic run `r`, whose list of results is `d`. -/
macro "paths " r:ident d:ident : tactic => `(tactic| (
  refine run_after (chips_holds K) hs hb $r fun o ho t ht hbt => ?_
  simp only [$d:ident, List.mem_cons, List.not_mem_nil, or_false] at ho
  repeat' first | (refine Or.elim ho ?_ ?_ <;> (clear ho; intro ho))
  all_goals subst ho))

set_option hygiene false in
/-- The path at hand ends at the template `τ` and changes at most the cells `l`. -/
macro "path_to " τ:term:max l:term:max : tactic => `(tactic| (
  obtain ⟨h1, hn, hc, e, u⟩ := path (τ := $τ) $l ht rfl rfl rfl
  sem at hn
  sem at hc))

set_option hygiene false in
/-- The path at hand cannot happen. -/
macro "no_path" : tactic => `(tactic| (
  exfalso
  have hn := ht.needs
  sem at hn
  omega))

set_option hygiene false in
/-- If the path does not write cell `c`, note that. -/
macro "old " c:term:max : tactic => `(tactic| try have := u $c rfl rfl)

/-- Decides the conditions in the rules by arithmetic. -/
macro "ifs" : tactic => `(tactic| simp (disch := omega) only [Bool.false_eq_true, reduceIte, ite_eq_left, ite_eq_right])


/-- Arithmetic with a few undecided conditions. -/
macro "arith" : tactic => `(tactic| first
  | omega | (ifs; omega) | (ifs; split <;> omega) | (split <;> omega) | (split <;> split <;> omega))

/-- The cell `$84` holds the state of the stick during the logic: bit 0 up, bit 1 down, 0 when pressed. -/
structure Stick (v : Nat) (up down : Bool) : Prop where
  up : v % 2 = (!up).toNat
  down : v / 2 % 2 = (!down).toNat

/-- Two cells that have to be followed besides `Abs`: the stick, and the number of barns to go. -/
structure Side (v w : Nat) (ram : Nat → Nat) : Prop where
  stick : ram 0x04 = v
  left : ram 0x53 = w

theorem Side.of {v w : Nat} {ram ram' : Nat → Nat} (h : Side v w ram) (h1 : ram' 0x04 = ram 0x04) (h2 : ram' 0x53 = ram 0x53) :
    Side v w ram' := ⟨h1.trans h.stick, h2.trans h.left⟩

theorem key_pass : closes rom mark (memN [0xF60D]) 100 keep [at' mark] [at' 0xF60D] = true := by decide +kernel

def wakes : List SState := eval_states% (go [0xF62C] (at' 0xF60D)).getD []
theorem wakes_run : go [0xF62C] (at' 0xF60D) = some wakes := by decide +kernel
def resets : List SState := eval_states% (go [0xF004, 0xF66D] (at' 0xF62C)).getD []
theorem resets_run : go [0xF004, 0xF66D] (at' 0xF62C) = some resets := by decide +kernel
def starts : List SState := eval_states% (go [0xF01B, 0xF689] (at' 0xF66D)).getD []
theorem starts_run : go [0xF01B, 0xF689] (at' 0xF66D) = some starts := by decide +kernel

/-- A knock counts as a pressed key. -/
def awake (S : Barn.State) (i : Input) : Bool := i.up || i.down || i.button || i.other || decide (S.tmr ≠ 0)

theorem awake_false : awake S i = false ↔ i.up = false ∧ i.down = false ∧ i.other = false ∧ i.button = false ∧ S.tmr = 0 := by
  unfold awake; cases i.up <;> cases i.down <;> cases i.other <;> cases i.button <;> simp

theorem wake_eq : wake S i = if awake S i = true then { S with quiet := 0 } else S := rfl

theorem not_n (b : Bool) : (!b).toNat = 1 ↔ b = false := by cases b <;> decide
theorem not_n0 (b : Bool) : (!b).toNat = 0 ↔ b = true := by cases b <;> decide

theorem stick_free {v : Nat} {S : Barn.State} {i : Input} (h : S.tmr = 0) (h1 : v % 2 = (!i.up).toNat) (h2 : v / 2 % 2 = (!i.down).toNat) :
    Stick v (i.up || decide (S.tmr ≠ 0)) (i.down || decide (S.tmr ≠ 0)) := by
  rw [show decide (S.tmr ≠ 0) = false by simp [h], Bool.or_false, Bool.or_false]; exact ⟨h1, h2⟩
theorem stick_knock {S : Barn.State} {i : Input} (h : S.tmr ≠ 0) :
    Stick 0 (i.up || decide (S.tmr ≠ 0)) (i.down || decide (S.tmr ≠ 0)) := by
  rw [show decide (S.tmr ≠ 0) = true by simp [h], Bool.or_true, Bool.or_true]; exact ⟨rfl, rfl⟩

theorem wake_step (hK : Shows i K) {s : MS} (hs : SRel rom (env K s.ram) (at' 0xF60D) s) (hb : s.Bytes) (A : Abs s.ram S)
    (next : ∀ t, SRel rom (env K t.ram) (at' 0xF62C) t → t.Bytes → Abs t.ram (wake S i) →
      Stick (t.ram 4) (i.up || decide (S.tmr ≠ 0)) (i.down || decide (S.tmr ≠ 0)) → Go K P t) : Then K P s := by
  have h1 := A.tmr
  have h2 := hK.up
  have h3 := hK.down
  have h4 := hK.any
  have h5 := hK.button
  have h6 := hK.byte
  have h7 := A.quiet
  paths wakes_run wakes
  all_goals
    path_to (at' 0xF62C) [0x04, 0x28]
    refine next t h1 hbt ?_ ?_
    · rw [wake_eq]
      rcases Bool.eq_false_or_eq_true (awake S i) with ha | ha
      · rw [ite_eq_left ha]
        keep_abs A e but quiet
        · by_cases hz : t.ram 0x28 = 0
          · exact hz
          · exfalso
            have h4' := h4.mp (by omega)
            have h5' := (not_n _).mp (show (!i.button).toNat = 1 by omega)
            have h0 : awake S i = false := awake_false.mpr ⟨h4'.1, h4'.2.1, h4'.2.2, h5', by omega⟩
            rw [h0] at ha; cases ha
      · rw [ite_eq_right (by rw [ha]; exact Bool.false_ne_true)]
        obtain ⟨a1, a2, a3, a4, a5⟩ := awake_false.mp ha
        have := h4.mpr ⟨a1, a2, a3⟩
        rw [(not_n _).mpr a4] at h5
        keep_abs A e but quiet
        · first
            | exact Eq.trans (u _ rfl rfl) h7
            | omega
    · first
        | exact stick_free (by omega) (by omega) (by omega)
        | (rw [show t.ram 4 = 0 by omega]; exact stick_knock (by omega))

theorem reset_step (hK : Shows i K) {v w : Nat} {s : MS} (hs : SRel rom (env K s.ram) (at' 0xF62C) s) (hb : s.Bytes) (A : Abs s.ram S)
    (hv : Side v w s.ram)
    (next1 : i.reset = true → ∀ t, SRel rom (env K t.ram) { at' 0xF004 with x := some (.lit 0xA8) } t → t.Bytes → Abs t.ram S → Go K P t)
    (next2 : i.reset = false → ∀ t, SRel rom (env K t.ram) (at' 0xF66D) t → t.Bytes → Abs t.ram S → Side v w t.ram → Go K P t) :
    Then K P s := by
  have h1 := hK.reset
  have h2 := hK.select
  paths resets_run resets
  · path_to { at' 0xF004 with x := some (.lit 0xA8) } []
    refine next1 ((not_n0 _).mp (by omega)) t h1 hbt (A.congr fun i hi => e i (by revert i; decide))
  all_goals first
    | no_path
    | (path_to (at' 0xF66D) []
       exact next2 ((not_n _).mp (by omega)) t h1 hbt (A.congr fun i hi => u i (by revert i; decide) (by revert i; decide)) (hv.of (u _ rfl rfl) (u _ rfl rfl)))

/-- Play begins with the button. -/
def begun (S : Barn.State) : Barn.State := if S.on then S else { S with on := true, f := 1 }

theorem start_step (hK : Shows i K) {v w : Nat} {s : MS} (hs : SRel rom (env K s.ram) (at' 0xF66D) s) (hb : s.Bytes) (A : Abs s.ram S)
    (hv : Side v w s.ram)
    (next1 : (128 ≤ S.quiet ∨ S.over = true) ∨ S.on = false ∧ i.button = false →
      ∀ t, SRel rom (env K t.ram) (at' 0xF01B) t → t.Bytes → Abs t.ram S → Go K P t)
    (next2 : ¬ (128 ≤ S.quiet ∨ S.over = true) → S.on = true ∨ i.button = true →
      ∀ t, SRel rom (env K t.ram) (at' 0xF689) t → t.Bytes → Abs t.ram (begun S) → Side v w t.ram → Go K P t) : Then K P s := by
  have h1 := A.quiet
  have h3 := A.on
  have h4 := hK.button
  have h5 := hb.ram 0x28
  rcases A.over' with ⟨hov, h2⟩ | ⟨hov, h2⟩ <;> cases hon : S.on <;> cases hbt' : i.button <;> rw [hon] at h3 <;> rw [hbt'] at h4 <;>
    simp only [Bool.toNat_true, Bool.toNat_false, Bool.not_true, Bool.not_false] at h3 h4
  all_goals
    paths starts_run starts
    all_goals first
      | no_path
      | (path_to (at' 0xF01B) []
         refine next1 ?_ t h1 hbt (A.congr fun i hi => u i (by revert i; decide) (by revert i; decide))
         first
           | exact .inl (.inr hov)
           | exact .inr ⟨hon, hbt'⟩
           | exact .inl (.inl (by omega)))
      | (path_to (at' 0xF689) [0x01, 0x4F]
         refine next2 (fun h => h.elim (fun h => by omega) fun h => by rw [hov] at h; cases h)
           (by first | exact .inl hon | exact .inr hbt') t h1 hbt ?_ (hv.of (u _ rfl rfl) (u _ rfl rfl))
         unfold begun
         rw [hon]
         first
           | (rw [ite_eq_left rfl]
              exact A.congr fun i hi => u i (by revert i; decide) (by revert i; decide))
           | (rw [ite_eq_right Bool.false_ne_true]
              keep_abs A e but f on
              · exact hc.2
              · exact hc.1))

end Barn.Code
