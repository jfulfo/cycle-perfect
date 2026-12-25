import Cartridge.Lanes

/-!
# One frame of the program is one step of the rules

The stages follow the program from `$F29A` to `$F4A4`.  At each stage the RAM is described in terms of the
race `run S inputs k` of the written rules; at the end it shows `run S inputs' (k + 1)`.
-/

namespace Dragster.Cartridge
open Dragster Sym Mos Atari

/-! ### What the flags mean -/

theorem isZero_1 {a : Nat} : (Mos.isZero a).toNat = 1 ↔ a = 0 := by
  unfold Mos.isZero; cases a <;> simp [Nat.beq]
theorem isZero_0 {a : Nat} : (Mos.isZero a).toNat = 0 ↔ a ≠ 0 := by
  unfold Mos.isZero; cases a <;> simp [Nat.beq]
theorem bit7_1 {a : Nat} : (Mos.bit7 a).toNat = 1 ↔ a / 128 % 2 = 1 := by
  unfold Mos.bit7; have : a / 128 % 2 = 0 ∨ a / 128 % 2 = 1 := by omega
  rcases this with h | h <;> rw [h] <;> decide
theorem bit7_0 {a : Nat} : (Mos.bit7 a).toNat = 0 ↔ a / 128 % 2 = 0 := by
  unfold Mos.bit7; have : a / 128 % 2 = 0 ∨ a / 128 % 2 = 1 := by omega
  rcases this with h | h <;> rw [h] <;> decide
theorem ble_1 {a b : Nat} : (Nat.ble a b).toNat = 1 ↔ a ≤ b := by
  constructor
  · intro h; exact Nat.le_of_ble_eq_true (toNat_true h)
  · intro h; rw [Nat.ble_eq_true_of_le h]; rfl
theorem ble_0 {a b : Nat} : (Nat.ble a b).toNat = 0 ↔ b < a := by
  constructor
  · intro h; have := toNat_false h
    exact Nat.lt_of_not_le fun hh => by rw [Nat.ble_eq_true_of_le hh] at this; cases this
  · intro h
    cases hh : Nat.ble a b with
    | false => rfl
    | true => exact absurd (Nat.le_of_ble_eq_true hh) (by omega)

/-- Turn the conditions of a `Post` into arithmetic. -/
macro "sem" " at " h:ident : tactic => `(tactic|
  simp only [Needs, Sets, all, List.map, List.cons_append, List.nil_append, yes, no, eqE, geE, zE, negE, cl, lt,
    E.ev, U.ev, B.ev, T.ev, isZero_1, isZero_0, bit7_1, bit7_0, Mos.cmpCarry, Mos.addCarry, ble_1, ble_0,
    and_true] at $h:ident)

/-! ### Safety and the invariant -/

/-- 1. If the finish branch is taken for player `x` with no EARLY or BLOWN picture, the clock is a valid
decimal number and shows at least 5.5778 s.
2. Whenever the game logic starts (once per frame), the clock of a player who is marked as finished with
no EARLY or BLOWN picture is blank or shows at least 5.5778 s. -/
def Safe (s : State) : Prop :=
  (s.cpu.pc = 0xF39E → s.cpu.z = false → s.ram (84 + s.cpu.x) = 0 →
    ClockValid s.ram s.cpu.x ∧ 55778 ≤ time s.ram s.cpu.x) ∧
  (s.cpu.pc = 0xF226 → ∀ p, p < 2 → Final s.ram p)

theorem safe_special : AtSpecialOnly Safe := fun s h =>
  ⟨fun hh => absurd h (by rw [hh]; decide), fun hh => absurd h (by rw [hh]; decide)⟩

def points : List SState := logic :: display ++ (sound 0 ++ sound 1)

/-- The invariant: a known program point, and RAM that makes sense for both players. -/
def J (s : State) : Prop := s.Bytes ∧ World s.ram ∧ ∃ t, t ∈ points ∧ SRel s.ram t s

abbrev Go (s : State) : Prop := Leads ntsc Safe J s

theorem two_cases {P : Nat → Prop} (h0 : P 0) (h1 : P 1) {p : Nat} (hp : p < 2) : P p := by
  rcases two hp with h | h <;> rw [h] <;> assumption

/-- `p` is 0 or 1 and the goal is a fact about fixed lists of cells. -/
elab "mem" h:ident : tactic => Lean.Elab.Tactic.withMainContext do
  let hE ← Lean.Elab.Tactic.elabTerm h none
  let p := (← Lean.instantiateMVars (← Lean.Meta.inferType hE)).getAppArgs[2]!
  let goal ← Lean.Elab.Tactic.getMainGoal
  let motive ← Lean.Meta.mkLambdaFVars #[p] (← Lean.instantiateMVars (← goal.getType))
  let a ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (motive.beta #[Lean.toExpr (0 : Nat)])
  let b ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (motive.beta #[Lean.toExpr (1 : Nat)])
  goal.assign (Lean.mkAppN (Lean.mkConst ``two_cases) #[motive, a, b, p, hE])
  Lean.Elab.Tactic.replaceMainGoal [a.mvarId!, b.mvarId!]
  Lean.Elab.Tactic.evalTactic (← `(tactic| all_goals (first | decide | (dsimp only [Post.same, List.map]; decide))))

theorem points_top : ∀ p, p < 2 → at0 0xF016 p ∈ points := by decide +kernel
theorem points_466 : ∀ p, p < 2 → at' 0xF466 p ∈ points := by decide +kernel
theorem points_4A4 : ∀ p, p < 2 → at' 0xF4A4 p ∈ points := by decide +kernel

/-! ### What stays fixed while player `p` is served -/

/-- The other player's lane, and whose turn it is. -/
structure Common (p : Nat) (ram : Nat → Nat) : Prop where
  turn : ram 1 % 2 = 1 - p
  other : Lane ram (1 - p) ((ram 1 + 1) % 256) (ram 13 - 1)

theorem Common.next {p : Nat} {q : Post} {ρ : Nat → Nat} {t : State} (C : Common p ρ) (h : q.Holds keep ρ t)
    (sub : ∀ i, i ∈ 1 :: 13 :: laneCells (1 - p) → i ∈ q.same keep) (h57 : 128 ≤ ρ 57 → 128 ≤ t.ram 57) :
    Common p t.ram := by
  have e1 := h.same 1 (sub 1 (List.mem_cons_self ..))
  have e13 := h.same 13 (sub 13 (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  refine ⟨by rw [e1]; exact C.turn, ?_⟩
  rw [e1, e13]
  exact C.other.congr
    (fun i hi => h.same i (sub i (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi)))) e13 h57

/-- Player `p` has been served. -/
theorem Common.world {p : Nat} (hp : p < 2) {ram : Nat → Nat} (C : Common p ram)
    (h : Lane ram p ((ram 1 + 2) % 256) (ram 13 - 2)) : World ram := by
  refine ⟨1 - p, by omega, ?_, C.other, ?_⟩
  · have := C.turn; omega
  · rw [show 1 - (1 - p) = p by omega]; exact h

/-- Facts about the running race that do not change while its step is being computed.  `n` is the number
of clock ticks after this step. -/
structure Running (p : Nat) (ram : Nat → Nat) (S : Start) (inputs : Nat → Input) (k n : Nat) : Prop where
  racing : (Dragster.run S inputs k).status = .racing
  early : (Dragster.run S inputs k).early = false
  gear : (Dragster.run S inputs k).car.gear ≤ 4
  frame : S.frameAt k = ram 1
  count : S.countdownAt k = ram 13
  clock : ClockIs ram p n
  ticks : n = if ram 13 = 0 then (Dragster.run S inputs k).clock + 1 else (Dragster.run S inputs k).clock
  inTime : ¬ clockLimit ≤ n * tick
  cc : ram (76 + p) = (Dragster.run S inputs k).car.gear + 128 * (Dragster.run S inputs k).car.clutch.toNat
  held : ram (86 + p) = bif (Dragster.run S inputs k).car.held then 0 else 4
  notBlown : ram (78 + p) = 0
  notDone : ram (82 + p) = 0
  noPicture : ram (84 + p) = 0

theorem Running.next {p : Nat} {q : Post} {ρ : Nat → Nat} {t : State} {S : Start} {inputs : Nat → Input}
    {k n : Nat} (R : Running p ρ S inputs k n) (h : q.Holds keep ρ t)
    (sub : ∀ i, i ∈ [1, 13, 51 + p, 53 + p, 55 + p, 78 + p, 82 + p, 84 + p, 86 + p] → i ∈ q.same keep)
    (hcc : t.ram (76 + p) = ρ (76 + p)) : Running p t.ram S inputs k n := by
  simp only [List.forall_mem_cons] at sub
  obtain ⟨s1, s13, s51, s53, s55, s78, s82, s84, s86, _⟩ := sub
  have hk := R.clock
  refine ⟨R.racing, R.early, R.gear, by rw [h.same _ s1]; exact R.frame, by rw [h.same _ s13]; exact R.count, ?_,
    by rw [h.same _ s13]; exact R.ticks, R.inTime, by rw [hcc]; exact R.cc, by rw [h.same _ s86]; exact R.held,
    by rw [h.same _ s78]; exact R.notBlown, by rw [h.same _ s82]; exact R.notDone,
    by rw [h.same _ s84]; exact R.noPicture⟩
  unfold ClockIs ClockValid time at hk ⊢
  rw [h.same _ s13, h.same _ s51, h.same _ s53, h.same _ s55]; exact hk

/-- What is known about player `p`'s engine cells whatever else happened. -/
structure Engine (p : Nat) (ram : Nat → Nat) : Prop where
  rpm : ram (40 + p) < 32
  cc : ram (76 + p) ∈ gearCells
  notDone : ram (82 + p) = 0

theorem out_lane {p f c : Nat} {ram : Nat → Nat} (E : Engine p ram) (h : ram (84 + p) ≠ 0) : Lane ram p f c :=
  ⟨E.rpm, fun _ => E.cc, .inl (.inr (.inl h)), fun h => absurd E.notDone h⟩

/-! ### The rules' step, in two parts -/

/-- `inputs` with step `k` replaced. -/
def withInput (inputs : Nat → Input) (k : Nat) (i : Input) : Nat → Input :=
  fun j => if j = k then i else inputs j

theorem run_withInput (S : Start) (inputs : Nat → Input) (k : Nat) (i : Input) :
    ∀ j, j ≤ k → Dragster.run S (withInput inputs k i) j = Dragster.run S inputs j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro h
    rw [Dragster.run, Dragster.run, ih (by omega)]
    have : withInput inputs k i j = inputs j := by unfold withInput; rw [ite_eq_right (by omega)]
    rw [this]

theorem run_step (S : Start) (inputs : Nat → Input) (k : Nat) (i : Input) :
    Dragster.run S (withInput inputs k i) (k + 1) =
      (Dragster.run S inputs k).step (S.frameAt k) (S.countdownAt k) i := by
  rw [Dragster.run, run_withInput S inputs k i k (Nat.le_refl _)]
  have : withInput inputs k i k = i := by unfold withInput; rw [ite_eq_left rfl]
  rw [this]

def effective (c : Car) : Nat := if c.clutch then 0 else c.gear

/-- RPM after the engine has bogged down or not, and the new speed. -/
def pulled (g rpm speed : Nat) : Nat × Nat :=
  (if g ≠ 0 ∧ speed + 16 ≤ speedLimit rpm g then rpm - 1 else rpm,
   if g = 0 then speed else if speed < speedLimit rpm g then speed + 2
   else if speedLimit rpm g < speed then speed - 1 else speed)

theorem next_eq {f : Nat} {i : Input} {c : Car} (h : ¬ 32 ≤ throttle f (effective c) i.fire c.rpm) :
    c.next f i = some
      { rpm := (pulled (effective c) (throttle f (effective c) i.fire c.rpm) c.speed).1
        speed := (pulled (effective c) (throttle f (effective c) i.fire c.rpm) c.speed).2
        gear := if (c.held && !i.left) = true then min (c.gear + 1) 4 else c.gear
        clutch := if (c.held && !i.left) = true then false else if (i.left && !c.held) = true then true else c.clutch
        held := i.left } := by
  unfold Car.next
  simp only [effective] at h ⊢
  rw [ite_eq_right h]
  rfl

end Dragster.Cartridge
