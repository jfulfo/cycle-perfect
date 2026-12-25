import Cart.Code.Logic2
/-!
# The logic, third part: the geese move (`$F756` to `$F7E7`)
-/
namespace Barn.Code
open Barn Mach Mos Atari Sym

variable {K : Nat → Nat} {P : MS → Prop} {S : Barn.State} {i : Input} {v : Nat}

/-! ### Tables and masks -/

theorem low_and (a : Nat) : (a &&& 240) % 16 = 0 := by
  rw [show (16 : Nat) = 2 ^ 4 from rfl, Nat.and_mod_two_pow, show 240 % 2 ^ 4 = 0 from rfl, Nat.and_zero]
theorem low_or (a b : Nat) : (a &&& 240 ||| b) % 16 = b % 16 := by
  rw [show (16 : Nat) = 2 ^ 4 from rfl, Nat.or_mod_two_pow, Nat.and_mod_two_pow, show 240 % 2 ^ 4 = 0 from rfl, Nat.and_zero, Nat.zero_or]

theorem tab_type : ∀ i, i < 4 → romByte rom ((0xFD0B + i) % 4096) = cart.gooseType i := by decide +kernel
theorem type_ok : ∀ i, i < 4 → cart.gooseType i = 0 ∨ cart.gooseType i = 4 := by decide +kernel
theorem tab_next : romByte rom ((0xFD01 + 4) % 4096) = cart.gooseNext 4 ∧ cart.gooseNext 4 ≤ 162 := by decide +kernel
theorem tab_limit : romByte rom ((0xFD06 + 4) % 4096) = cart.gooseLimit 4 := by decide +kernel
theorem bits : cart.gooseBit 1 = 4 ∧ cart.gooseBit 2 = 2 ∧ cart.gooseBit 3 = 1 := by decide +kernel

/-! ### One lane -/

/-- Where a goose gets to (before wrapping is looked at). -/
def flown (dx : Nat) (g : Lane) : Nat := ((if g.x = 0 then 160 else g.x) + 256 - (dx + 255) % 256) % 256

theorem move_on {dx : Nat} {g : Lane} (h : flown dx g ≠ 0 ∧ flown dx g < 161) :
    moveLane cart dx g = ({ g with x := flown dx g, copy := if flown dx g < cart.gooseLimit g.typ then g.typ else 0 }, false) := ite_eq_left h
theorem move_copy {dx : Nat} {g : Lane} (h : ¬ (flown dx g ≠ 0 ∧ flown dx g < 161)) (hc : g.copy ≠ 0) :
    moveLane cart dx g = ({ g with x := cart.gooseNext g.copy, copy := 0, typ := 0 }, false) :=
  (ite_eq_right h).trans (ite_eq_left hc)
theorem move_off {dx : Nat} {g : Lane} (h : ¬ (flown dx g ≠ 0 ∧ flown dx g < 161)) (hc : g.copy = 0) :
    moveLane cart dx g = ({ g with num := (g.num + 1) % 4, typ := cart.gooseType ((g.num + 1) % 4), x := 0 }, true) :=
  (ite_eq_right h).trans (ite_eq_right (fun hh => hh hc))

/-- The three things that can happen to the cells of a lane whose goose flies: it flies on, the second copy takes over, it is gone. -/
def Flies (dx : Nat) (g : Lane) (x c n t : Nat) (x' c' n' t' : Nat) : Prop :=
  (flown dx g ≠ 0 ∧ flown dx g < 161 ∧ x' = flown dx g ∧ n' = n ∧ t' = t ∧
    (flown dx g < romByte rom ((0xFD06 + t) % 4096) ∧ c' = (c &&& 240 ||| t) ∨ romByte rom ((0xFD06 + t) % 4096) ≤ flown dx g ∧ c' = (c &&& 240))) ∨
  (¬ (flown dx g ≠ 0 ∧ flown dx g < 161) ∧ c % 16 ≠ 0 ∧ x' = romByte rom ((0xFD01 + c % 16) % 4096) ∧ c' = (c &&& 240) ∧ t' = 0 ∧ n' = n) ∨
  (¬ (flown dx g ≠ 0 ∧ flown dx g < 161) ∧ c % 16 = 0 ∧ x' = 0 ∧ c' = c ∧ n' = (n + 1) % 256 % 4 ∧
    t' = romByte rom ((0xFD0B + (n + 1) % 256 % 4) % 4096))

/-- What that means for the rules. -/
theorem fly {ram ram' : Nat → Nat} {k dx : Nat} {g : Lane} (A : LaneAbs ram k g) (hd : dx < 256)
    (e1 : ram' (0x6D + k) = ram (0x6D + k)) (e2 : ram' (0x31 + k) = ram (0x31 + k)) (e3 : ram' (0x2C + k) = ram (0x2C + k))
    (h : Flies dx g (ram (0x68 + k)) (ram (0x60 + k)) (ram (0x42 + k)) (ram (0x45 + k)) (ram' (0x68 + k)) (ram' (0x60 + k)) (ram' (0x42 + k)) (ram' (0x45 + k))) :
    LaneAbs ram' k (moveLane cart dx g).1 ∧ ((moveLane cart dx g).2 = true ↔ ¬ (flown dx g ≠ 0 ∧ flown dx g < 161) ∧ ram (0x60 + k) % 16 = 0) := by
  have t1 := A.x
  have t2 := A.copy
  have t3 := A.num
  have t4 := A.typ
  have t5 := A.anim
  have t6 := A.hit
  have t7 := A.tmr
  have r1 := A.xR
  have r2 := A.copyR
  have r3 := A.numR
  have r4 := A.typR
  unfold Flies at h
  rcases h with ⟨a1, a2, a3, a4, a5, a6⟩ | ⟨a1, a2, a3, a4, a5, a6⟩ | ⟨a1, a2, a3, a4, a5, a6⟩
  · rw [move_on ⟨a1, a2⟩]
    refine ⟨?_, ⟨fun h => (Bool.false_ne_true h).elim, fun h => (h.1 ⟨a1, a2⟩).elim⟩⟩
    have key : ram' (0x60 + k) % 16 = if flown dx g < cart.gooseLimit g.typ then g.typ else 0 := by
      rw [t4] at a6
      rcases r4 with h | h <;> rw [h] at a6 ⊢
      · rcases a6 with ⟨_, a6⟩ | ⟨_, a6⟩ <;> rw [a6]
        · rw [low_or]; split <;> rfl
        · rw [low_and]; split <;> rfl
      · rw [tab_limit] at a6
        rcases a6 with ⟨h, a6⟩ | ⟨h, a6⟩ <;> rw [a6]
        · rw [low_or, ite_eq_left h]
        · rw [low_and, ite_eq_right (by omega)]
    exact ⟨a3, key, a4.trans t3, a5.trans t4, e1.trans t5, by rw [e2]; exact t6, e3.trans t7, by dsimp only; omega,
      by dsimp only; split <;> omega, r3, r4⟩
  · rw [move_copy a1 (by omega)]
    refine ⟨?_, ⟨fun h => (Bool.false_ne_true h).elim, fun h => (a2 h.2).elim⟩⟩
    have h4 : g.copy = 4 := by omega
    rw [show ram (0x60 + k) % 16 = 4 by omega, tab_next.1] at a3
    exact ⟨by dsimp only; rw [h4]; exact a3, by rw [a4]; exact low_and _, a6.trans t3, a5, e1.trans t5, by rw [e2]; exact t6, e3.trans t7,
      by dsimp only; rw [h4]; exact tab_next.2, .inl rfl, r3, .inl rfl⟩
  · rw [move_off a1 (by omega)]
    refine ⟨?_, ⟨fun _ => ⟨a1, a2⟩, fun _ => rfl⟩⟩
    rw [tab_type _ (by omega), show (ram (0x42 + k) + 1) % 256 % 4 = (g.num + 1) % 4 by omega] at a6
    exact ⟨a3, by rw [a4]; exact t2, by dsimp only; omega, a6, e1.trans t5, by rw [e2]; exact t6, e3.trans t7,
      Nat.zero_le _, r2, by dsimp only; omega, type_ok _ (by omega)⟩

/-! ### The loop over the lanes: lane 3 first; the accumulator holds the flying geese, shifted -/

def laneAt (k : Nat) : SState := { at' 0xF75B with x := some (.lit k), cells := [(0, some (.lit 0))] }
def named (σ : SState) : SState := { σ with a := some (.cell 260) }

theorem name_a {ρ : Nat → Nat} {τ : SState} {t : MS} (h : SRel rom ρ τ t)
    (hl : (vLit τ.a && vLit τ.x && vLit τ.y && vLit τ.sp && vLit τ.c && vLit τ.z && vLit τ.d && vLit τ.n && vLit τ.v &&
      τ.cells.all (fun p => vLit p.2) && τ.facts.isEmpty) = true) (hρ : ∀ i, i < 128 → ρ i = t.ram i) :
    SRel rom (env (withA K t.cpu.a) t.ram) (named τ) t := by
  have h := relit h hl (ρ' := env (withA K t.cpu.a) t.ram) fun i hi => by rw [hρ i hi, env_lt hi]
  refine ⟨{ h.regs with a := ?_ }, h.pc, h.ram, h.facts⟩
  intro e' he; cases he
  simp only [E.ev, env, withA, show ¬ (260 : Nat) < 128 by omega, ite_true, ite_false]

theorem env_ram {K ram : Nat → Nat} (i : Nat) (h : i < 128) : env K ram i = ram i := env_lt h

theorem withA_a {K : Nat → Nat} {a : Nat} : withA K a 260 = a := rfl

def lane3 (S : Barn.State) (G : Nat) : Barn.State :=
  if G % 2 = 1 then { S with g3 := (moveLane cart S.dx S.g3).1, gf := if (moveLane cart S.dx S.g3).2 then S.gf ^^^ cart.gooseBit 3 else S.gf } else S

def lane2 (S : Barn.State) (G : Nat) : Barn.State :=
  if G % 2 = 1 then { S with g2 := (moveLane cart S.dx S.g2).1, gf := if (moveLane cart S.dx S.g2).2 then S.gf ^^^ cart.gooseBit 2 else S.gf } else S

def lane1 (S : Barn.State) (G : Nat) : Barn.State :=
  if G % 2 = 1 then { S with g1 := (moveLane cart S.dx S.g1).1, gf := if (moveLane cart S.dx S.g1).2 then S.gf ^^^ cart.gooseBit 1 else S.gf } else S

theorem lane3_abs {ram ram' : Nat → Nat} (A : Abs ram S) (hd : S.dx < 256)
    (e : ∀ i, memN (allBut [0x00, 107, 99, 69, 72, 0x50]) i = true → ram' i = ram i) (h0 : ram' 0 = 0)
    (h : Flies S.dx S.g3 (ram 107) (ram 99) (ram 69) (ram 72) (ram' 107) (ram' 99) (ram' 69) (ram' 72))
    (hg : (¬ (flown S.dx S.g3 ≠ 0 ∧ flown S.dx S.g3 < 161) ∧ ram 99 % 16 = 0 → ram' 0x50 = 1 ^^^ ram 0x50) ∧
      (¬ (¬ (flown S.dx S.g3 ≠ 0 ∧ flown S.dx S.g3 < 161) ∧ ram 99 % 16 = 0) → ram' 0x50 = ram 0x50)) {G : Nat} (hG : G % 2 = 1) :
    Abs ram' (lane3 S G) := by
  have M := fly (k := 3) A.g3 hd (e _ rfl) (e _ rfl) (e _ rfl) h
  unfold lane3
  rw [ite_eq_left hG]
  keep_abs A e but mode gf g3
  · exact h0
  · dsimp only
    by_cases hm : (moveLane cart S.dx S.g3).2 = true
    · rw [ite_eq_left hm, bits.2.2, Nat.xor_comm, ← A.gf]; exact hg.1 (M.2.mp hm)
    · rw [ite_eq_right hm]; exact (hg.2 fun h => hm (M.2.mpr h)).trans A.gf
  · exact M.1

theorem lane3_off {G : Nat} (hG : ¬ G % 2 = 1) : lane3 S G = S := ite_eq_right hG

theorem lane2_abs {ram ram' : Nat → Nat} (A : Abs ram S) (hd : S.dx < 256)
    (e : ∀ i, memN (allBut [0x00, 106, 98, 68, 71, 0x50]) i = true → ram' i = ram i) (h0 : ram' 0 = 0)
    (h : Flies S.dx S.g2 (ram 106) (ram 98) (ram 68) (ram 71) (ram' 106) (ram' 98) (ram' 68) (ram' 71))
    (hg : (¬ (flown S.dx S.g2 ≠ 0 ∧ flown S.dx S.g2 < 161) ∧ ram 98 % 16 = 0 → ram' 0x50 = 2 ^^^ ram 0x50) ∧
      (¬ (¬ (flown S.dx S.g2 ≠ 0 ∧ flown S.dx S.g2 < 161) ∧ ram 98 % 16 = 0) → ram' 0x50 = ram 0x50)) {G : Nat} (hG : G % 2 = 1) :
    Abs ram' (lane2 S G) := by
  have M := fly (k := 2) A.g2 hd (e _ rfl) (e _ rfl) (e _ rfl) h
  unfold lane2
  rw [ite_eq_left hG]
  keep_abs A e but mode gf g2
  · exact h0
  · dsimp only
    by_cases hm : (moveLane cart S.dx S.g2).2 = true
    · rw [ite_eq_left hm, bits.2.1, Nat.xor_comm, ← A.gf]; exact hg.1 (M.2.mp hm)
    · rw [ite_eq_right hm]; exact (hg.2 fun h => hm (M.2.mpr h)).trans A.gf
  · exact M.1

theorem lane2_off {G : Nat} (hG : ¬ G % 2 = 1) : lane2 S G = S := ite_eq_right hG

theorem lane1_abs {ram ram' : Nat → Nat} (A : Abs ram S) (hd : S.dx < 256)
    (e : ∀ i, memN (allBut [0x00, 105, 97, 67, 70, 0x50]) i = true → ram' i = ram i) (h0 : ram' 0 = 0)
    (h : Flies S.dx S.g1 (ram 105) (ram 97) (ram 67) (ram 70) (ram' 105) (ram' 97) (ram' 67) (ram' 70))
    (hg : (¬ (flown S.dx S.g1 ≠ 0 ∧ flown S.dx S.g1 < 161) ∧ ram 97 % 16 = 0 → ram' 0x50 = 4 ^^^ ram 0x50) ∧
      (¬ (¬ (flown S.dx S.g1 ≠ 0 ∧ flown S.dx S.g1 < 161) ∧ ram 97 % 16 = 0) → ram' 0x50 = ram 0x50)) {G : Nat} (hG : G % 2 = 1) :
    Abs ram' (lane1 S G) := by
  have M := fly (k := 1) A.g1 hd (e _ rfl) (e _ rfl) (e _ rfl) h
  unfold lane1
  rw [ite_eq_left hG]
  keep_abs A e but mode gf g1
  · exact h0
  · dsimp only
    by_cases hm : (moveLane cart S.dx S.g1).2 = true
    · rw [ite_eq_left hm, bits.1, Nat.xor_comm, ← A.gf]; exact hg.1 (M.2.mp hm)
    · rw [ite_eq_right hm]; exact (hg.2 fun h => hm (M.2.mpr h)).trans A.gf
  · exact M.1

theorem lane1_off {G : Nat} (hG : ¬ G % 2 = 1) : lane1 S G = S := ite_eq_right hG

/-- The geese move; which picture they show is copied later. -/
def fliesOn (S : Barn.State) : Barn.State := lane1 (lane2 (lane3 S S.gf) (S.gf / 2)) (S.gf / 2 / 2)

set_option hygiene false in
/-- One round of the loop. -/
macro "lane_round " r:ident d:ident g:term:max Ag:term:max l:term:max τ:term:max ab:ident off:ident c1:term:max c2:term:max c3:term:max c4:term:max : tactic => `(tactic| (
  have hd := hb.ram 0x58
  have hdx := A.dx
  have L := $Ag
  have t1 : s.ram $c1 = ($g).x := L.x
  have hfl0 : ($g).x = 0 → flown S.dx $g = (160 + 256 - (S.dx + 255) % 256) % 256 := by
    unfold flown; intro h; simp only [h, ite_true]
  have hfl1 : ($g).x ≠ 0 → flown S.dx $g = (($g).x + 256 - (S.dx + 255) % 256) % 256 := by
    unfold flown; intro h; simp only [h, ite_false]
  refine run_after (withA_holds K s.cpu.a) hs hb $r fun o ho t ht hbt => ?_
  simp only [$d:ident, List.mem_cons, List.not_mem_nil, or_false] at ho
  repeat' first | (refine Or.elim ho ?_ ?_ <;> (clear ho; intro ho))
  all_goals subst ho
  all_goals
    path_to $τ $l
    try simp only [withA_a] at hn
    have ha := ht.regs.a _ rfl
    sem at ha
    try simp only [withA_a] at ha
    clear ht hs
    refine next t (name_or h1) hbt ?_ (by omega) (hv.of (u _ rfl rfl) (u _ rfl rfl))
    first
      | (rw [$off:ident (show ¬ s.cpu.a % 2 = 1 by omega)]
         exact A.congr' (fun i hi => if h : i = 0 then by subst h; rw [A.mode]; omega else u i (by revert i; decide) (by revert i; decide))
           (fun k hk => by rw [u (0x60 + k) (by revert k; decide) (by revert k; decide)]))
      | (old $c1
         old $c2
         old $c3
         old $c4
         old 0x50
         clear u h1 next L hb hbt
         have hfl : flown S.dx $g = (if s.ram $c1 = 0 then 160 + 256 - (S.dx + 255) % 256 else s.ram $c1 + 256 - (S.dx + 255) % 256) % 256 := by
           split <;> omega
         clear hfl0 hfl1
         first
           | rw [ite_eq_left (show s.ram $c1 = 0 by omega)] at hfl
           | rw [ite_eq_right (show ¬ s.ram $c1 = 0 by omega)] at hfl
         refine $ab:ident A (by omega) (by assumption) (by omega) ?_ ⟨fun h => by omega, fun h => by omega⟩ (by omega)
         first
           | exact .inl ⟨by omega, by omega, by omega, by omega, by omega, .inl ⟨by omega, by omega⟩⟩
           | exact .inl ⟨by omega, by omega, by omega, by omega, by omega, .inr ⟨by omega, by omega⟩⟩
           | exact .inr (.inl ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩)
           | exact .inr (.inr ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩))))

end Barn.Code
