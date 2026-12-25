import Cart.Code.Tail
/-!
# From the finished logic to the next frame

`Pt K S s`: the machine is somewhere between the end of the logic (RAM shows `S`) and the start of the next frame (RAM shows
`draw cart S`).  `pt_after`: from there the program always gets to another such point.
-/
namespace Barn.Code
open Barn Mach Mos Atari Sym

variable {K : Nat → Nat} {P : MS → Prop} {S : Barn.State}

/-! ### The number packed into the high half of the copy flags -/

def packAt (k : Nat) : SState := { at' 0xF059 with x := some (.lit k) }
def packs (k : Nat) : List SState := (go [0xF059] (packAt k)).getD []
def packs1 : List SState := eval_states% packs 1
def packs2 : List SState := eval_states% packs 2
def packs3 : List SState := eval_states% packs 3
theorem packs_run : go [0xF059] (packAt 1) = some packs1 ∧ go [0xF059] (packAt 2) = some packs2 ∧ go [0xF059] (packAt 3) = some packs3 := by
  decide +kernel

theorem pack_low (c w : Nat) : (c % 16 ||| 2 * (2 * (2 * (2 * w % 256) % 256) % 256) % 256) % 16 = c % 16 := by
  rw [show (16 : Nat) = 2 ^ 4 from rfl, Nat.or_mod_two_pow, show 2 * (2 * (2 * (2 * w % 256) % 256) % 256) % 256 % 2 ^ 4 = 0 by omega,
    Nat.or_zero]
  omega

theorem pack_step {k : Nat} {l : List SState} (hr : go [0xF059] (packAt k) = some l) {s : MS} (hs : SRel rom (env K s.ram) (packAt k) s)
    (hb : s.Bytes) (hl : (l.all fun o => fits (allBut [0x60 + k]) o (packAt (k - 1))) = true)
    (hv : ∀ o, o ∈ l → ∀ t : MS, SRel rom (env K s.ram) o t → t.ram (0x60 + k) % 16 = s.ram (0x60 + k) % 16)
    (hk : k = 1 ∨ k = 2 ∨ k = 3) (A : Abs s.ram S)
    (next : ∀ t, SRel rom (env K t.ram) (packAt (k - 1)) t → t.Bytes → Abs t.ram S → Go K P t) : Then K P s := by
  refine run_after (chips_holds K) hs hb hr fun o ho t ht hbt => ?_
  obtain ⟨h1, h2⟩ := fits_sound (List.all_eq_true.mp hl o ho) ht
  refine next t h1 hbt (A.congr' (fun i hi => h2 i ?_) fun j hj => ?_)
  · rcases hk with rfl | rfl | rfl <;> (revert i; decide)
  · by_cases e : j = k
    · subst e; exact hv o ho t ht
    · rw [h2 (0x60 + j) ?_]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hk with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> first | decide | exact absurd rfl e

theorem packs1_low : ∀ o, o ∈ packs1 → ∀ (s t : MS), SRel rom (env K s.ram) o t → t.ram (0x60 + 1) % 16 = s.ram (0x60 + 1) % 16 := by
  intro o ho s t h
  simp only [packs1, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl
  all_goals
    have := h.sets rfl
    sem at this
    show t.ram 0x61 % 16 = _
    rw [this.2.2.2.1]; exact pack_low _ _

theorem packs2_low : ∀ o, o ∈ packs2 → ∀ (s t : MS), SRel rom (env K s.ram) o t → t.ram (0x60 + 2) % 16 = s.ram (0x60 + 2) % 16 := by
  intro o ho s t h
  simp only [packs2, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl
  all_goals
    have := h.sets rfl
    sem at this
    show t.ram 0x62 % 16 = _
    rw [this.2.2.2.1]; exact pack_low _ _

theorem packs3_low : ∀ o, o ∈ packs3 → ∀ (s t : MS), SRel rom (env K s.ram) o t → t.ram (0x60 + 3) % 16 = s.ram (0x60 + 3) % 16 := by
  intro o ho s t h
  simp only [packs3, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl
  all_goals
    have := h.sets rfl
    sem at this
    show t.ram 0x63 % 16 = _
    rw [this.2.2.2.1]; exact pack_low _ _

/-- The whole loop, three times round. -/
theorem pack_all {s : MS} (hs : SRel rom (env K s.ram) (packAt 3) s) (hb : s.Bytes) (A : Abs s.ram S)
    (next : ∀ t, SRel rom (env K t.ram) (packAt 0) t → t.Bytes → Abs t.ram S → Go K P t) : Then K P s :=
  pack_step packs_run.2.2 hs hb (by decide +kernel) (fun o ho t => packs3_low o ho s t) (by decide) A fun s1 h1 b1 A1 =>
    (pack_step packs_run.2.1 h1 b1 (by decide +kernel) (fun o ho t => packs2_low o ho s1 t) (by decide) A1 fun s2 h2 b2 A2 =>
      (pack_step packs_run.1 h2 b2 (by decide +kernel) (fun o ho t => packs1_low o ho s2 t) (by decide) A2 next).go h2 rfl).go h1 rfl

/-! ### The contacts -/

theorem or_hit {a b : Nat} {p q : Bool} (hb : b < 256) (h1 : bit7 a = p) (ha : a < 256) (h2 : b / 128 = q.toNat) :
    (a ||| b) / 128 = (q || p).toNat := by
  have h3 : a / 128 = p.toNat := by rw [← h1, bit7_n]; omega
  have := Nat.shiftRight_or_distrib (a := a) (b := b) (i := 7)
  simp only [Nat.shiftRight_eq_div_pow] at this
  rw [show (128 : Nat) = 2 ^ 7 from rfl, this, show (2 : Nat) ^ 7 = 128 from rfl, h2, h3]
  cases p <;> cases q <;> rfl

/-- The instruction `ORA CXP0FB`. -/
theorem ora_latch {s t : MS} {io : Io} (hpc : s.cpu.pc = 0xF485 ∨ s.cpu.pc = 0xF2F0) (h : next rom io s = some t) :
    t = ⟨{ s.cpu.nz (s.cpu.a ||| io 2 % 256) with a := s.cpu.a ||| io 2 % 256, pc := s.cpu.pc + 2 }, s.ram⟩ := by
  have hd : decode (rd (⟨rom, s.ram, io⟩ : Mem) s.cpu.pc) = some (.ORA, .zp) ∧ rd (⟨rom, s.ram, io⟩ : Mem) ((s.cpu.pc + 1) % 65536) = 2 := by
    rcases hpc with e | e <;> rw [e]
    · exact ⟨by rw [prog_eq (b := 5) (by decide +kernel)]; decide, prog_eq (by decide +kernel)⟩
    · exact ⟨by rw [prog_eq (b := 5) (by decide +kernel)]; decide, prog_eq (by decide +kernel)⟩
  unfold Mach.Atari.next Mos.step at h
  rw [hd.1] at h
  simp only [exec, Mn.kind, operandAddr, hd.2, execRead, Option.map_some, Option.some.injEq, Md.len] at h
  rw [← h]
  have : (s.cpu.pc + 2) % 65536 = s.cpu.pc + 2 := by rcases hpc with e | e <;> rw [e]
  rw [this]; rfl

/-- It can always be carried out. -/
theorem ora_runs {s : MS} {io : Io} (hpc : s.cpu.pc = 0xF485 ∨ s.cpu.pc = 0xF2F0) : ∃ t, next rom io s = some t := by
  have hd : decode (rd (⟨rom, s.ram, io⟩ : Mem) s.cpu.pc) = some (.ORA, .zp) := by
    rcases hpc with e | e <;> rw [e] <;> (rw [prog_eq (b := 5) (by decide +kernel)]; decide)
  unfold Mach.Atari.next Mos.step
  rw [hd]
  simp only [exec, Mn.kind, operandAddr, execRead, Option.map_some]
  exact ⟨_, rfl⟩

theorem goose_eq {ram : Nat → Nat} {k : Nat} {g : Lane} (hy : ram 0x0F = S.y) (hp : ram 0x10 = S.pa) (A : LaneAbs ram k g) :
    gooseTouched ram k = cart.goose k S.y g.x (g.copy ≠ 0) (g.anim / 16) S.pa := by
  unfold gooseTouched; rw [hy, hp, A.x, A.copy, A.anim]

theorem building_eq {ram : Nat → Nat} (A : Abs ram S) : buildingTouched ram = contact cart S := by
  unfold buildingTouched contact
  rw [A.y, A.pa, A.xb, A.x0, A.idx, A.wa, A.wide]
  by_cases h : ram 0x73 ≠ 0
  · rw [ite_eq_left h, ite_eq_left (by simpa using h)]
  · rw [ite_eq_right h, ite_eq_right (by simpa using h)]

/-- After `ORA CXP0FB`; cell 260 stands for the accumulator. -/
def hitAt (pc k : Nat) : SState := { lanePoint pc k with a := some (.cell 260) }
def hit0 : SState := { at' 0xF487 with a := some (.cell 260) }
def hitOut (k : Nat) (σ : SState) : SState :=
  { a := some (.bi .or (.cell 260) (.cell (0x31 + k))), x := σ.x, y := none, sp := some (.lit 255), pc := σ.pc, c := none, z := none
    d := some (.lit 0), n := none, v := none, cells := [(0x31 + k, some (.bi .or (.cell 260) (.cell (0x31 + k))))], facts := [] }

/-- What has to hold of the run after a latch: the contact flag, and nothing else, has changed. -/
def hitOK (k : Nat) (σ τ : SState) : Bool :=
  match go [0xF1D6, 0xF4A9] σ with
  | none => false
  | some l => l.all fun o => fits (allBut [0x31 + k]) o τ && vLe (getCell o.cells (0x31 + k)) (some (.bi .or (.cell 260) (.cell (0x31 + k))))

theorem hits_ok : hitOK 3 (hitAt 0xF2F2 3) (lanePoint 0xF1D6 3) = true ∧ hitOK 2 (hitAt 0xF2F2 2) (lanePoint 0xF1D6 2) = true ∧
    hitOK 1 (hitAt 0xF2F2 1) (lanePoint 0xF1D6 1) = true ∧ hitOK 0 hit0 (at' 0xF4A9) = true := by decide +kernel

/-- `K` with a name for the accumulator. -/
def withA (K : Nat → Nat) (a : Nat) (i : Nat) : Nat := if i = 260 then a else K i

theorem withA_holds (K : Nat → Nat) (a : Nat) : Holds (Chips K) (withA K a) :=
  fun _ _ h => ⟨h.keys.sticks, h.keys.switches, h.keys.fire⟩

theorem hit_step {k : Nat} {σ τ : SState} (hok : hitOK k σ τ = true) (hk : k < 4) {s : MS} (hs : SRel rom (env (withA K s.cpu.a) s.ram) σ s)
    (hσ : Nat.beq σ.pc mark = false) (hb : s.Bytes)
    (hτ : (vLit τ.a && vLit τ.x && vLit τ.y && vLit τ.sp && vLit τ.c && vLit τ.z && vLit τ.d && vLit τ.n && vLit τ.v &&
      τ.cells.all (fun p => vLit p.2) && τ.facts.isEmpty) = true)
    (next : ∀ t, SRel rom (env K t.ram) τ t → t.Bytes → Agree (allBut [0x31 + k]) s.ram t.ram →
      t.ram (0x31 + k) = s.cpu.a ||| s.ram (0x31 + k) → Go K P t) : Go K P s := by
  unfold hitOK at hok
  split at hok
  · cases hok
  · rename_i l hl
    refine run_leads (withA_holds K s.cpu.a) hs hb hl hσ fun o ho t ht hbt => ?_
    have := List.all_eq_true.mp hok o ho
    rw [Bool.and_eq_true] at this
    obtain ⟨h1, h2⟩ := fits_sound this.1 ht
    refine next t (relit h1 hτ fun i hi => by rw [env_lt hi, env_lt hi]) hbt h2 ?_
    have := (vLe_rel this.2 (ht.ram _ (by omega))) _ rfl
    simp only [E.ev, B.ev, env, withA, show ¬ (260 : Nat) < 128 by omega, ite_true, ite_false, ite_eq_left (show 0x31 + k < 128 by omega)] at this
    exact this.symm

/-! ### The whole picture -/

/-- The rules' state while part `j` is being drawn: the contacts of the lanes 3, 2, 1 and of the building come in one by one. -/
def dr (S : Barn.State) : Nat → Barn.State
  | 0 | 1 => S
  | 2 => { S with g3 := drawLane cart 3 S.y S.pa S.g3 }
  | 3 => { S with g3 := drawLane cart 3 S.y S.pa S.g3, g2 := drawLane cart 2 S.y S.pa S.g2 }
  | 4 => { S with g3 := drawLane cart 3 S.y S.pa S.g3, g2 := drawLane cart 2 S.y S.pa S.g2, g1 := drawLane cart 1 S.y S.pa S.g1 }
  | _ => { S with g3 := drawLane cart 3 S.y S.pa S.g3, g2 := drawLane cart 2 S.y S.pa S.g2, g1 := drawLane cart 1 S.y S.pa S.g1,
                  hit := S.hit || contact cart S }

theorem draw_eq : drawCount (drawSink (drawAnim (dr S 5))) = draw cart S := by
  unfold draw drawCount drawSink drawAnim dr
  by_cases h : S.f % 8 = 0
  · simp only [h, ite_true]
  · simp only [h, ite_false]

theorem lane_hit {ram ram' : Nat → Nat} {k a : Nat} {g : Lane} (hk : k = 1 ∨ k = 2 ∨ k = 3) (hy : ram 0x0F = S.y) (hp : ram 0x10 = S.pa)
    (A : LaneAbs ram k g) (hb : ∀ i, ram i < 256) (h : Agree (allBut [0x31 + k]) ram ram') (ha : a < 256)
    (hr : ram' (0x31 + k) = a ||| ram (0x31 + k)) (hg : bit7 a = gooseTouched ram k) : LaneAbs ram' k (drawLane cart k S.y S.pa g) := by
  have e : ∀ i, memN (allBut [0x31 + k]) i = true → ram' i = ram i := fun i hi => h i (memN_mem hi)
  rw [goose_eq hy hp A] at hg
  have hh : ram' (0x31 + k) / 128 = (drawLane cart k S.y S.pa g).hit.toNat := by
    rw [hr]; exact or_hit (hb _) hg ha A.hit
  rcases hk with rfl | rfl | rfl
  all_goals exact ⟨(e _ rfl).trans A.x, by rw [e _ rfl]; exact A.copy, (e _ rfl).trans A.num, (e _ rfl).trans A.typ, (e _ rfl).trans A.anim, hh,
      (e _ rfl).trans A.tmr, A.xR, A.copyR, A.numR, A.typR⟩

/-- At a latch of lane `k`. -/
theorem lane_step {k : Nat} (hk : k = 1 ∨ k = 2 ∨ k = 3) (hok : hitOK k (hitAt 0xF2F2 k) (lanePoint 0xF1D6 k) = true)
    {s : MS} (hs : SRel rom (env K s.ram) (lanePoint 0xF2F0 k) s) (hb : s.Bytes)
    (next : ∀ t : MS, SRel rom (env K t.ram) (lanePoint 0xF1D6 k) t → t.Bytes → ∀ a, a < 256 → bit7 a = gooseTouched s.ram k →
      Agree (allBut [0x31 + k]) s.ram t.ram → t.ram (0x31 + k) = a ||| s.ram (0x31 + k) → Go K P t) : Then K P s := by
  refine ⟨fun io _ => ora_runs (.inr hs.pc), fun io t hc ht => ?_⟩
  have hbt := next_bytes hb ht
  have hx : s.cpu.x = k := (hs.regs.x _ rfl).symm
  have hg := hc.goose hs.pc
  rw [hx] at hg
  have e := ora_latch (.inr hs.pc) ht
  have ha : t.cpu.a = s.cpu.a ||| io 2 % 256 := by rw [e]
  have hr : t.ram = s.ram := by rw [e]
  have hs' : SRel rom (env (withA K t.cpu.a) t.ram) (hitAt 0xF2F2 k) t := by
    have r := hs.regs
    refine ⟨⟨?_, ?_, Rel.none _, ?_, Rel.none _, Rel.none _, ?_, Rel.none _, Rel.none _⟩, ?_, ?_, fun _ _ h => by cases h⟩
    · intro e' h; cases h; simp only [E.ev, env, withA, show ¬ (260 : Nat) < 128 by omega, ite_true, ite_false]
    · rw [e]; exact vLit_rel rfl r.x
    · rw [e]; exact vLit_rel rfl r.sp
    · rw [e]; exact vLit_rel rfl r.d
    · rw [e]; show s.cpu.pc + 2 = _; rw [hs.pc]; rfl
    · intro i hi
      rw [hr]
      have := hs.ram i hi
      simp only [hitAt, lanePoint, getCell] at this ⊢
      generalize Nat.beq i 0x5B = c at this ⊢
      cases c with
      | true => exact vLit_rel rfl this
      | false => intro e' h; cases h; exact env_lt hi
  refine hit_step hok (by omega) hs' ?_ hbt ?_ fun u hu hbu h1 h2 => next u hu hbu t.cpu.a hbt.a ?_ (hr ▸ h1) (by rw [h2, hr])
  · rcases hk with rfl | rfl | rfl <;> rfl
  · rfl
  · rw [ha]; exact hg

theorem building_step {s : MS} (hs : SRel rom (env K s.ram) (at' 0xF485) s) (hb : s.Bytes)
    (next : ∀ t : MS, SRel rom (env K t.ram) (at' 0xF4A9) t → t.Bytes → ∀ a, a < 256 → bit7 a = buildingTouched s.ram →
      Agree (allBut [0x31]) s.ram t.ram → t.ram 0x31 = a ||| s.ram 0x31 → Go K P t) : Then K P s := by
  refine ⟨fun io _ => ora_runs (.inl hs.pc), fun io t hc ht => ?_⟩
  have hbt := next_bytes hb ht
  have hg := hc.building hs.pc
  have e := ora_latch (.inl hs.pc) ht
  have ha : t.cpu.a = s.cpu.a ||| io 2 % 256 := by rw [e]
  have hr : t.ram = s.ram := by rw [e]
  have hs' : SRel rom (env (withA K t.cpu.a) t.ram) hit0 t := by
    have r := hs.regs
    refine ⟨⟨?_, Rel.none _, Rel.none _, ?_, Rel.none _, Rel.none _, ?_, Rel.none _, Rel.none _⟩, ?_, ?_, fun _ _ h => by cases h⟩
    · intro e' h; cases h; simp only [E.ev, env, withA, show ¬ (260 : Nat) < 128 by omega, ite_true, ite_false]
    · rw [e]; exact vLit_rel rfl r.sp
    · rw [e]; exact vLit_rel rfl r.d
    · rw [e]; show s.cpu.pc + 2 = _; rw [hs.pc]; rfl
    · intro i hi; rw [hr]; intro e' h; cases h; exact env_lt hi
  refine hit_step (k := 0) hits_ok.2.2.2 (by omega) hs' rfl hbt rfl fun u hu hbu h1 h2 => next u hu hbu t.cpu.a hbt.a ?_ (hr ▸ h1) (by rw [h2, hr])
  rw [ha]; exact hg

/-- **Between the logic and the next frame.** -/
inductive Pt (K : Nat → Nat) (S : Barn.State) (s : MS) : Prop
  | drawing (j : Nat) (hj : j < 6) (τ : SState) (hτ : τ ∈ part j) (h : SRel rom (env K s.ram) τ s) (hb : s.Bytes) (A : Abs s.ram (dr S j))
  | sound (τ : SState) (hτ : τ ∈ at' 0xF5BA :: (List.range 6).map soundLoop) (h : SRel rom (env K s.ram) τ s) (hb : s.Bytes)
      (A : Abs s.ram (drawAnim (dr S 5)))
  | wait (τ : SState) (hτ : τ ∈ [at' 0xF5CC, at' 0xF5D1]) (h : SRel rom (env K s.ram) τ s) (hb : s.Bytes)
      (A : Abs s.ram (drawSink (drawAnim (dr S 5))))
  | done (h : SRel rom (env K s.ram) (at' mark) s) (hb : s.Bytes) (A : Abs s.ram (draw cart S))

theorem part_begin {j : Nat} (hj : j < 6) {s : MS} (h : SRel rom (env K s.ram) (begins j) s) (hb : s.Bytes) (A : Abs s.ram (dr S j)) :
    Go K (Pt K S) s := .here (.drawing j hj _ (parts_begin j hj) h hb A)

theorem ends_after : ∀ j, j < 6 → ∀ s : MS, SRel rom (env K s.ram) (ends j) s → s.Bytes → Abs s.ram (dr S j) → Then K (Pt K S) s := by
  intro j hj s h hb A
  match j, hj with
  | 0, _ => exact pack_all h hb A fun t ht hbt At => part_begin (j := 1) (by decide) ht hbt At
  | 1, _ =>
    refine lane_step (by decide) hits_ok.1 h hb (fun t ht hbt a ha hg h1 h2 => part_begin (j := 2) (by decide) ht hbt ?_)
    have e : ∀ i, memN (allBut [0x34]) i = true → t.ram i = s.ram i := fun i hi => h1 i (memN_mem hi)
    have g := lane_hit (by decide) A.y A.pa A.g3 hb.ram h1 ha h2 hg
    unfold dr
    keep_abs A e but g3
    · exact g
  | 2, _ =>
    refine lane_step (by decide) hits_ok.2.1 h hb (fun t ht hbt a ha hg h1 h2 => part_begin (j := 3) (by decide) ht hbt ?_)
    have e : ∀ i, memN (allBut [0x33]) i = true → t.ram i = s.ram i := fun i hi => h1 i (memN_mem hi)
    have g := lane_hit (S := S) (by decide) A.y A.pa A.g2 hb.ram h1 ha h2 hg
    unfold dr
    keep_abs A e but g2
    · exact g
  | 3, _ =>
    refine lane_step (by decide) hits_ok.2.2.1 h hb (fun t ht hbt a ha hg h1 h2 => part_begin (j := 4) (by decide) ht hbt ?_)
    have e : ∀ i, memN (allBut [0x32]) i = true → t.ram i = s.ram i := fun i hi => h1 i (memN_mem hi)
    have g := lane_hit (S := S) (by decide) A.y A.pa A.g1 hb.ram h1 ha h2 hg
    unfold dr
    keep_abs A e but g1
    · exact g
  | 4, _ =>
    refine building_step h hb fun t ht hbt a ha hg h1 h2 => part_begin (j := 5) (by decide) ht hbt ?_
    have e : ∀ i, memN (allBut [0x31]) i = true → t.ram i = s.ram i := fun i hi => h1 i (memN_mem hi)
    rw [building_eq A] at hg
    unfold dr
    keep_abs A e but hit
    · show t.ram 0x31 / 128 = _
      rw [h2]; exact or_hit (hb.ram _) hg ha A.hit
  | 5, _ =>
    refine closes_after (chips_holds K) tail_pass (List.mem_singleton.mpr rfl) h hb fun τ hτ t ht hbt ha => ?_
    cases List.mem_singleton.mp hτ
    exact (anim_step ht hbt (A.congr ha) fun u hu hbu Au => .here (.sound _ (by decide) hu hbu Au)).go ht rfl

/-- **From each of these points the program always gets to another one.** -/
theorem pt_after {s : MS} (h : Pt K S s) (hm : s.cpu.pc ≠ mark) : Then K (Pt K S) s := by
  rcases h with ⟨j, hj, τ, hτ, h, hb, A⟩ | ⟨τ, hτ, h, hb, A⟩ | ⟨τ, hτ, h, hb, A⟩ | ⟨h, _, _⟩
  · cases hx : exits j τ.pc with
    | true =>
      have := List.all_eq_true.mp (parts_end j hj) τ hτ
      rw [hx] at this
      obtain ⟨h1, h2⟩ := fits_sound (this : fits keep τ (ends j) = true) h
      exact ends_after j hj s h1 hb A
    | false =>
      exact closes_after (chips_holds K) (parts_closed j hj) (List.mem_filter.mpr ⟨hτ, by rw [hx]; rfl⟩) h hb
        fun u hu t ht hbt ha => .here (.drawing j hj u hu ht hbt (A.congr ha))
  · rcases List.mem_cons.mp hτ with rfl | hτ
    · exact sink_step h hb A fun t ht hbt At => .here (.wait _ (by decide) ht hbt At)
    · exact closes_after (chips_holds K) sound_pass hτ h hb fun u hu t ht hbt ha => .here (.sound u hu ht hbt (A.congr ha))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl
    · exact closes_after (chips_holds K) wait_pass (List.mem_singleton.mpr rfl) h hb
        fun u hu t ht hbt ha => .here (.wait u hu ht hbt (A.congr ha))
    · exact count_step h hb A fun t ht hbt At => .here (.done ht hbt (draw_eq (S := S) ▸ At))
  · exact absurd h.pc hm

end Barn.Code
