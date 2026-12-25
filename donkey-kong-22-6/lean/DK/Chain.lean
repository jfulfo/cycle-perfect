import DK.Glue
/-!
# The interrupt handler and the main loop as a whole

The segments H, P, K1, K3, E1, E2, S, F and the main loop M are covered by certificates; so are the enemies against Jumpman when he touches a
hazard square (one certificate for each case of `squareCases`: he dies) and the enemies against the hammer (one for each case of `hamCases`: the
hammer never hits a square).  The four pieces of code that handle Jumpman's movement (J, J1), the hammer, rivets and edges (R) and the timer (X) are
described by the hypothesis `Exact`: a family of
properties `I i` of the memory cells they own (positions, rivet flags, timer), one for each place between two segments.
`chain` proves that a machine that starts in the main loop with `I 0` never reaches the end of the level.
-/
namespace DK

/-- lives and the note that the bonus life was given; only the main loop changes them -/
def phCell (a : Nat) : Bool := Nat.beq a 0x6228 || Nat.beq a 0x622D
/-- the two hammers: there, in hand, x, y, two sizes -/
def hamCell (a : Nat) : Bool := (within 0x6680 0x669B a) && ((Nat.beq (a % 16) 0 || (Nat.beq (a % 16) 1 || Nat.beq (a % 16) 3)) || (Nat.beq (a % 16) 5 || (Nat.beq (a % 16) 9 || Nat.beq (a % 16) 10)))
/-- the three picture cells of each of the eight rivets -/
def rivetCell (a : Nat) : Bool := (within 0x752A 0x753C a || within 0x76CA 0x76DC a) && Nat.blt ((a + 5 - bif Nat.blt a 0x7600 then 0x752A else 0x76CA) % 5) 3
/-- the memory cells that belong to Jumpman, the rivets (flags, count, picture), the hammers and the timer -/
def owned (a : Nat) : Bool :=
  phCell a || (Nat.beq a 0x6200 || (within 0x6203 0x6207 a || (Nat.beq a 0x620C || (within 0x620E 0x6219 a || (within 0x621A 0x621D a || (within 0x621E 0x6223 a ||
    (within 0x6290 0x629A a || (within 0x62B0 0x62B5 a || (within 0x6386 0x6388 a || (hamCell a || rivetCell a))))))))))
/-- the parts of the memory in which owned cells lie -/
def page (a : Nat) : Prop := (0x6200 ≤ a ∧ a < 0x6A00) ∨ (0x7400 ≤ a ∧ a < 0x7800)
/-- a check of every cell of these parts -/
def allP (p : Nat → Bool) : Bool := allT p 11 0x6200 && allT p 10 0x7400
theorem allP_ok {p : Nat → Bool} (h : allP p = true) {a : Nat} (ha : page a) : p a = true := by
  unfold allP at h; rw [Bool.and_eq_true] at h
  rcases ha with ha | ha
  · exact allT_ok h.1 ha.1 (Nat.lt_of_lt_of_le ha.2 (by decide))
  · exact allT_ok h.2 ha.1 (Nat.lt_of_lt_of_le ha.2 (by decide))
theorem page_ram {a : Nat} (h : page a) : isRam a = true := by
  rcases h with h | h
  · exact isRam_iff.2 (.inl ⟨by omega, by omega⟩)
  · exact isRam_iff.2 (.inr ⟨by omega, by omega⟩)
/-- the record of a hammer hit -/
def hitCell (a : Nat) : Bool := Nat.beq a 0x6345 || within 0x6350 0x6355 a
abbrev Ram := Nat → Nat
/-- `P` is a property of the cells `o` only -/
def Of (o : Nat → Bool) (P : Ram → Prop) : Prop := ∀ r r' : Ram, (∀ a, o a = true → r a = r' a) → P r → P r'

/-- lives and bonus flag have these values -/
def Ph (v : Nat × Nat) (r : Ram) : Prop := r 0x6228 = v.1 ∧ r 0x622D = v.2
/-- the owned cells without these two -/
def ownedM (a : Nat) : Bool := owned a && !phCell a

/-- a state in which segment `A` of table `T` can start, during an interrupt of `s0` -/
def At (R T : Nat) (s0 : S) (P : Ram → Prop) (A : AS) (s : S) : Prop :=
  ∃ ρ, Env R T ρ ∧ Sat R T ρ s0.sp A s ∧ Fr R s0.sp s0 ρ ∧ P s.m.ram

/-- places from which the handler goes on safely for `n` steps -/
abbrev Cont := List (Nat × (Ram → Prop) × AS)
def Safe (R : Nat) (s0 : S) (n : Nat) (K : Cont) : Prop := ∀ r ∈ K, ∀ j, j ≤ n → ∀ s, At R r.1 s0 r.2.1 r.2.2 s → Ok j s

/-- the certificate never writes a cell of `o` -/
def Cert.keeps (c : Cert) (o : Nat → Bool) : Bool := allP fun a => !o a || keptC (cls c.T a)
def stoFree (o : Nat → Bool) (A : AS) : Bool := A.sto.all fun p => !o p.1
theorem stoFree_ok {o} {A : AS} (h : stoFree o A = true) {a} (ha : o a = true) : look A.sto a = none := by
  cases hl : look A.sto a with
  | none => rfl
  | some v => have := List.all_eq_true.1 h _ (look_mem hl); simp only [ha] at this; cases this

theorem kept_cells {o : Nat → Bool} (ho : ∀ a, o a = true → page a) {c : Cert} {R ρ b A s} (hk : c.keeps o = true) (hf : stoFree o A = true)
    (hs : Sat R c.T ρ b A s) : ∀ a, o a = true → s.m.ram a = ρ a := by
  intro a ha
  have h1 := ho a ha
  have h2 := allP_ok hk h1
  simp only [ha, Bool.not_true, Bool.false_or] at h2
  exact hs.v a (page_ram h1) h2 (stoFree_ok hf ha)

theorem owned_page : ∀ a, owned a = true → page a := by
  intro a h
  simp only [owned, phCell, hamCell, rivetCell, Bool.or_eq_true, Bool.and_eq_true, within_iff, or_assoc] at h
  unfold page
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;> first | omega | (have := Nat.eq_of_beq_eq_true h; omega)
theorem hit_page : ∀ a, hitCell a = true → page a := by
  intro a h
  simp only [hitCell, Bool.or_eq_true, within_iff] at h
  unfold page
  rcases h with h | h <;> first | omega | (have := Nat.eq_of_beq_eq_true h; omega)

/-! ### The record of a hammer hit: nothing, or enemy `7 - n` of the first list, or an enemy of one of the other two lists -/
def hitCases : List Sto :=
  let r (n : V) (k : Nat) : Sto := [(0x6354, n), (0x6353, .k 0x20), (0x6352, .k 0x64), (0x6351, .k 0), (0x6345, .k k), (0x6350, .k 1)]
  [(0x6350, .k 0), (0x6345, .k 0)] :: ((List.range 5).map fun n => r (.k n) 0) ++ [r ⟨0, 4, 0, none⟩ 1, r ⟨0, 4, 0, none⟩ 2]
def isHit (r : Ram) (h : Sto) : Prop := ∀ p ∈ h, p.2.lo ≤ r p.1 ∧ r p.1 ≤ p.2.hi
def HitAny (r : Ram) : Prop := ∃ h ∈ hitCases, isHit r h
def NoHit (r : Ram) : Prop := r 0x6350 = 0 ∧ r 0x6345 = 0
theorem hitAny_of : Of hitCell HitAny := by
  intro r r' h ⟨x, hx, hp⟩
  refine ⟨x, hx, fun p hm => ?_⟩
  have hc : ∀ x ∈ hitCases, ∀ p ∈ x, hitCell p.1 = true := by decide +kernel
  rw [← h _ (hc x hx p hm)]; exact hp p hm
theorem noHit_of : Of hitCell NoHit := by
  intro r r' h ⟨h1, h2⟩
  exact ⟨by rw [← h _ (by decide)]; exact h1, by rw [← h _ (by decide)]; exact h2⟩
def plainV (v : V) : Bool := Nat.beq v.z 0 && match v.e with | none => true | some (.k n) => Nat.beq n v.lo && Nat.beq v.lo v.hi | _ => false
theorem plainV_ok {v : V} {x : Nat} (h : plainV v = true) (h1 : v.lo ≤ x) (h2 : x ≤ v.hi) (ρ : Nat → Nat) : v.den ρ x := by
  simp only [plainV, Bool.and_eq_true] at h
  refine ⟨h1, h2, by rw [Nat.eq_of_beq_eq_true h.1]; simp, fun e he => ?_⟩
  have h3 := h.2
  rw [he] at h3
  cases e with
  | k n =>
    simp only [Bool.and_eq_true] at h3
    have := Nat.eq_of_beq_eq_true h3.1; have := Nat.eq_of_beq_eq_true h3.2
    simp only [E.ev]; omega
  | _ => cases h3
theorem hit_den {h : Sto} (hh : h ∈ hitCases) {r : Ram} (hr : isHit r h) (ρ : Nat → Nat) : ∀ p ∈ h, p.2.den ρ (r p.1) := by
  intro p hp
  have hc : (hitCases.all fun x => x.all fun p => plainV p.2) = true := by decide +kernel
  have h1 := hr p hp
  exact plainV_ok (List.all_eq_true.1 (List.all_eq_true.1 hc h hh) p hp) h1.1 h1.2 ρ

/-- the state shows which record there is -/
def hitOf (T : Nat) (W : AS) : Bool := hitCases.any fun h => h.all fun p => isCell p.1 && (Nat.ble p.2.lo (cellV T W.sto p.1).lo && Nat.ble (cellV T W.sto p.1).hi p.2.hi)
theorem hitOf_ok {R T ρ b W s} (h : hitOf T W = true) (hs : Sat R T ρ b W s) : HitAny s.m.ram := by
  obtain ⟨x, hx, h1⟩ := List.any_eq_true.1 h
  refine ⟨x, hx, fun p hp => ?_⟩
  have h2 := List.all_eq_true.1 h1 p hp
  simp only [Bool.and_eq_true, Nat.ble_eq] at h2
  have h3 := (hs.cells _ h2.1).1
  exact ⟨Nat.le_trans h2.2.1 h3.1, Nat.le_trans h3.2.1 h2.2.2⟩

/-! ### One segment -/
theorem Cert.start {c : Cert} {R k : Nat} (hc : c.closed R k) (hm : c.d.masked = true) {ρ : Nat → Nat} {b : Nat} {A : AS} {s : S} {n : Nat}
    (hv : c.covers A = true) (hE : Env R c.T ρ) (hs : Sat R c.T ρ b A s)
    (hx : ∀ W, c.mem W → c.exit W = true → ∀ s' j, j ≤ n → Sat R c.T ρ b W s' → Ok j s') : Ok n s := by
  unfold Cert.covers at hv
  split at hv
  case h_2 => cases hv
  rename_i l hl
  obtain ⟨W, hW, hsub⟩ := List.any_eq_true.1 hv
  have hpc : A.pc = W.pc := by
    unfold AS.sub at hsub
    rw [Bool.and_eq_true] at hsub
    exact Nat.eq_of_beq_eq_true hsub.1
  exact Cert.run hc hE (intOk_masked hm _ n) hx n (Nat.le_refl _) W ⟨l, by rw [← hpc]; exact hl, hW⟩ s (AS.sub_ok hsub hs)

/-- every exit state of `c` fits one of the continuations -/
def Cert.leads (c : Cert) (o : Nat → Bool) (K : List (Nat × AS)) : Bool := c.ns.flat.all fun W => !c.exit W || (stoFree o W &&
  K.any fun r => linkA c.T W r.2 && linkT c.T r.1 W.sto r.2.sto)
theorem Cert.leads_ok {c : Cert} {o K} (h : c.leads o K = true) {W} (hm : c.mem W) (hx : c.exit W = true) :
    stoFree o W = true ∧ ∃ r ∈ K, linkA c.T W r.2 = true ∧ linkT c.T r.1 W.sto r.2.sto = true := by
  obtain ⟨l, hl, hW⟩ := hm
  have h3 := List.all_eq_true.1 h W (CT.find_flat hl hW)
  rw [hx] at h3
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h3
  obtain ⟨r, hr, hr'⟩ := List.any_eq_true.1 h3.2
  rw [Bool.and_eq_true] at hr'
  exact ⟨h3.1, r, hr, hr'⟩

/-- a segment that keeps all cells on which `P` depends -/
theorem seg_keep {c : Cert} {R k : Nat} (hc : c.closed R k) (hm : c.d.masked = true) {o : Nat → Bool} (ho : ∀ a, o a = true → page a)
    (hk : c.keeps o = true) {P : Ram → Prop} (hP : Of o P) {K : List (Nat × AS)} (hl : c.leads o K = true) {A : AS} (hv : c.covers A = true)
    (hf : stoFree o A = true) {s0 s : S} {n : Nat} (hs : At R c.T s0 P A s) (hK : ∀ r ∈ K, ∀ j, j ≤ n → ∀ s', At R r.1 s0 P r.2 s' → Ok j s') : Ok n s := by
  obtain ⟨ρ, hE, hs, hF, hp⟩ := hs
  have h1 := kept_cells ho hk hf hs
  refine Cert.start hc hm hv hE hs fun W hW hWx s' j hj hs' => ?_
  obtain ⟨h2, r, hr, h3, h4⟩ := Cert.leads_ok hl hW hWx
  have h5 := kept_cells ho hk h2 hs'
  obtain ⟨h6, h7⟩ := link_ok h4 h3 hs'
  exact hK r hr j hj s' ⟨_, h6, h7, hF.reb hs', hP _ _ (fun a ha => by rw [h1 a ha, h5 a ha]) hp⟩

/-- the state shows that there is no record of a hit -/
def noHitOf (T : Nat) (W : AS) : Bool := Nat.beq (cellV T W.sto 0x6350).hi 0 && Nat.beq (cellV T W.sto 0x6345).hi 0
theorem noHitOf_ok {R T ρ b W s} (h : noHitOf T W = true) (hs : Sat R T ρ b W s) : NoHit s.m.ram := by
  simp only [noHitOf, Bool.and_eq_true] at h
  have h1 := (hs.cells 0x6350 (by decide)).1.2.1; have h2 := (hs.cells 0x6345 (by decide)).1.2.1
  rw [Nat.eq_of_beq_eq_true h.1] at h1; rw [Nat.eq_of_beq_eq_true h.2] at h2
  exact ⟨Nat.le_zero.1 h1, Nat.le_zero.1 h2⟩
/-- the life flag 6200 is unchanged or 0 -/
def lifeOk (T : Nat) (W : AS) : Bool := match look W.sto 0x6200 with | none => keptC (cls T 0x6200) | some v => Nat.beq v.hi 0
theorem lifeOk_ok {R T ρ b W s} (h : lifeOk T W = true) (hs : Sat R T ρ b W s) : s.m.ram 0x6200 = 0 ∨ s.m.ram 0x6200 = ρ 0x6200 := by
  unfold lifeOk at h
  split at h
  · rename_i hl; exact .inr (hs.v _ (by decide) h hl)
  · rename_i v hl
    have h1 := (hs.cells 0x6200 (by decide)).1
    simp only [cellV, hl] at h1
    have h2 := h1.2.1
    rw [Nat.eq_of_beq_eq_true h] at h2
    exact .inl (Nat.le_zero.1 h2)
/-- what a segment that may set the life flag to 0 does to a property of the cells `o` -/
def Dying (o : Nat → Bool) (P : Ram → Prop) (r : Ram) : Prop := ∃ m, P m ∧ (∀ a, o a = true → m a = r a) ∧ (r 0x6200 = 0 ∨ r 0x6200 = m 0x6200)
/-- exits with a record of a hit go to `K1`, exits without one go to `K2` -/
def Cert.leads2 (c : Cert) (o : Nat → Bool) (K1 K2 : List (Nat × AS)) : Bool := keptC (cls c.T 0x6200) && c.ns.flat.all fun W => !c.exit W || ((stoFree o W && lifeOk c.T W) &&
  ((hitOf c.T W && K1.any fun r => linkA c.T W r.2 && linkT c.T r.1 W.sto r.2.sto) || (noHitOf c.T W && K2.any fun r => linkA c.T W r.2 && linkT c.T r.1 W.sto r.2.sto)))

/-- a segment that makes the record of a hit -/
theorem seg_hit {c : Cert} {R k : Nat} (hc : c.closed R k) (hm : c.d.masked = true) {o : Nat → Bool} (ho : ∀ a, o a = true → page a)
    (hk : c.keeps o = true) {K1 K2 : List (Nat × AS)} (hl : c.leads2 o K1 K2 = true) {A : AS} (hv : c.covers A = true)
    (hf : stoFree o A = true) (h62 : look A.sto 0x6200 = none) {s0 s : S} {n : Nat} {P : Ram → Prop} (hs : At R c.T s0 P A s)
    (h1 : ∀ r ∈ K1, ∀ j, j ≤ n → ∀ s', At R r.1 s0 (fun m => Dying o P m ∧ HitAny m) r.2 s' → Ok j s')
    (h2 : ∀ r ∈ K2, ∀ j, j ≤ n → ∀ s', At R r.1 s0 (fun m => Dying o P m ∧ NoHit m) r.2 s' → Ok j s') : Ok n s := by
  obtain ⟨ρ, hE, hs, hF, hp⟩ := hs
  have k1 := kept_cells ho hk hf hs
  refine Cert.start hc hm hv hE hs fun W hW hWx s' j hj hs' => ?_
  obtain ⟨l, hl', hW'⟩ := hW
  unfold Cert.leads2 at hl
  rw [Bool.and_eq_true] at hl
  have h3 := List.all_eq_true.1 hl.2 W (CT.find_flat hl' hW')
  rw [hWx] at h3
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true] at h3
  have k2 := kept_cells ho hk h3.1.1 hs'
  have k4 := lifeOk_ok h3.1.2 hs'
  rw [← hs.v 0x6200 (by decide) hl.1 h62] at k4
  have k3 : Dying o P s'.m.ram := ⟨_, hp, fun a ha => by rw [k1 a ha, k2 a ha], k4⟩
  rcases h3.2 with ⟨h4, h5⟩ | ⟨h4, h5⟩
  · obtain ⟨r, hr, h5⟩ := List.any_eq_true.1 h5
    rw [Bool.and_eq_true] at h5
    obtain ⟨h6, h7⟩ := link_ok h5.2 h5.1 hs'
    exact h1 r hr j hj s' ⟨_, h6, h7, hF.reb hs', k3, hitOf_ok h4 hs'⟩
  · obtain ⟨r, hr, h5⟩ := List.any_eq_true.1 h5
    rw [Bool.and_eq_true] at h5
    obtain ⟨h6, h7⟩ := link_ok h5.2 h5.1 hs'
    exact h2 r hr j hj s' ⟨_, h6, h7, hF.reb hs', k3, noHitOf_ok h4 hs'⟩

/-! ### Changing one entry of a table -/
def setG (T a g : Nat) : Nat := T ^^^ ((gl T a ^^^ g) <<< (24 * (a - 0x6000)))
theorem gl_lt (T a : Nat) : gl T a < 2 ^ 24 := Nat.mod_lt _ (by decide)
theorem gl_bit (T a j : Nat) : (gl T a).testBit j = (decide (j < 24) && T.testBit (24 * (a - 0x6000) + j)) := by
  unfold gl
  rw [show (16777216 : Nat) = 2 ^ 24 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
theorem setG_ne {T a b g : Nat} (hg : g < 2 ^ 24) (ha : 0x6000 ≤ a) (hb : 0x6000 ≤ b) (h : b ≠ a) : gl (setG T a g) b = gl T b := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [gl_bit, gl_bit]
  by_cases hj : j < 24
  · simp only [hj, decide_true, Bool.true_and]
    unfold setG
    rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
    have hd : gl T a ^^^ g < 2 ^ 24 := Nat.xor_lt_two_pow (gl_lt T a) hg
    by_cases hc : 24 * (b - 0x6000) + j ≥ 24 * (a - 0x6000)
    · have h1 : 24 ≤ 24 * (b - 0x6000) + j - 24 * (a - 0x6000) := by omega
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hd (Nat.pow_le_pow_right (by decide) h1)), Bool.and_false, Bool.xor_false]
    · simp only [hc, decide_false, Bool.false_and, Bool.xor_false]
  · simp only [hj, decide_false, Bool.false_and]
theorem setG_eq {T a g : Nat} (hg : g < 2 ^ 24) : gl (setG T a g) a = g := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [gl_bit]
  by_cases hj : j < 24
  · simp only [hj, decide_true, Bool.true_and]
    unfold setG
    rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_xor, Nat.add_sub_cancel_left, gl_bit]
    simp only [hj, decide_true, Bool.true_and, ge_iff_le, Nat.le_add_right]
    cases T.testBit (24 * (a - 0x6000) + j) <;> cases g.testBit j <;> rfl
  · simp only [hj, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hg (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-- the entry of an unwritten cell may be replaced by any range that contains its value -/
theorem setG_sat {R T ρ b W s a lo hi} (hs : Sat R T ρ b W s) (ha : isRam a = true) (ha6 : 0x6000 ≤ a) (hT : cls T a = 3) (hlo : lo < 256) (hhi : hi < 256)
    (hl : look W.sto a = none) (hr : lo ≤ s.m.ram a ∧ s.m.ram a ≤ hi) : Sat R (setG T a (0x30000 + 256 * hi + lo)) ρ b W s := by
  have hg : 0x30000 + 256 * hi + lo < 2 ^ 24 := by omega
  have hne : ∀ c, isCell c = true → c ≠ a → gl (setG T a (0x30000 + 256 * hi + lo)) c = gl T c := by
    intro c hc hn
    refine setG_ne hg ha6 ?_ hn
    simp only [isCell, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · have := isRam_iff.1 hc; omega
    · have := Nat.eq_of_beq_eq_true hc; unfold maskCell at this; omega
  have hcl : cls (setG T a (0x30000 + 256 * hi + lo)) a = 3 := by unfold cls; rw [setG_eq hg]; omega
  refine { hs with cells := ?_, v := ?_, ex := ?_ }
  · intro c hc
    refine ⟨?_, (hs.cells c hc).2⟩
    by_cases h : c = a
    · subst h
      unfold cellV
      rw [hl]
      refine base_ok (fun _ => ?_) (hs.cells c hc).2 (fun h => ?_) (extra3 (by omega))
      · rw [setG_eq hg]; omega
      · rw [hcl] at h; cases h
    · have h1 := (hs.cells c hc).1
      unfold cellV base cls at h1 ⊢
      rw [hne c hc h]; exact h1
  · intro c hc hk hn
    by_cases h : c = a
    · subst h; exact hs.v c hc (by rw [hT]; rfl) hn
    · refine hs.v c hc ?_ hn
      unfold cls at hk ⊢; rwa [hne c (isCell_ram hc) h] at hk
  · intro c hc
    by_cases h : c = a
    · subst h; exact extra3 (by omega)
    · have h1 := hs.ex c hc
      unfold Extra cls at h1 ⊢
      rw [hne c hc h]; exact h1

/-! ### Cases: a state whose cells lie in given ranges fits the table with these ranges -/
/-- ranges of some cells -/
abbrev Case := List (Nat × Nat × Nat)
def inCase (c : Case) (r : Ram) : Prop := ∀ p ∈ c, p.2.1 ≤ r p.1 ∧ r p.1 ≤ p.2.2
def refT (T : Nat) : Case → Nat
  | [] => T
  | p :: c => refT (setG T p.1 (0x30000 + 256 * p.2.2 + p.2.1)) c
/-- the cells of the case are RAM, not written by the segment, and not in the store -/
def refOk (sto : Sto) (T : Nat) : Case → Bool
  | [] => true
  | p :: c => (isRam p.1 && (Nat.ble 0x6000 p.1 && (Nat.beq (cls T p.1) 3 && (Nat.blt p.2.1 256 && (Nat.blt p.2.2 256 && (look sto p.1).isNone))))) &&
      refOk sto (setG T p.1 (0x30000 + 256 * p.2.2 + p.2.1)) c
theorem refT_sat {R ρ b s} {A : AS} (c : Case) : ∀ T : Nat, refOk A.sto T c = true → inCase c s.m.ram → Sat R T ρ b A s → Sat R (refT T c) ρ b A s := by
  induction c with
  | nil => intro T _ _ hs; exact hs
  | cons p c ih =>
    intro T h hc hs
    simp only [refOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩ := h
    exact ih _ h7 (fun q hq => hc q (List.mem_cons_of_mem _ hq))
      (setG_sat hs h1 (Nat.le_of_ble_eq_true h2) (Nat.eq_of_beq_eq_true h3) (blt_iff.1 h4) (blt_iff.1 h5) h6 (hc p List.mem_cons_self))
/-- from table `T` to the table `T'` of a segment that covers one case only -/
def caseOk (T T' : Nat) (A : AS) (c : Case) : Bool := refOk A.sto T c && (linkA (refT T c) A A && linkT (refT T c) T' A.sto A.sto)
theorem At.case {R T T' s0 s} {P : Ram → Prop} {A : AS} {c : Case} (h : caseOk T T' A c = true) (hs : At R T s0 P A s) (hc : inCase c s.m.ram) : At R T' s0 P A s := by
  obtain ⟨ρ, h1, h2, h3, h4⟩ := hs
  simp only [caseOk, Bool.and_eq_true] at h
  obtain ⟨g1, g2, g3⟩ := h
  have h5 := refT_sat c T g1 hc h2
  obtain ⟨h6, h7⟩ := link_ok g3 g2 h5
  exact ⟨_, h6, h7, h3.reb h5, h4⟩

/-- Jumpman touches one of the two hazard squares: |x - 73| < 12 or |x - 8D| < 12, and |y - 50| < 14 -/
def squareCases : List Case :=
  [(0x68, 0x72), (0x73, 0x7E), (0x82, 0x8C), (0x8D, 0x98)].flatMap fun x => [(0x43, 0x4F), (0x50, 0x5D)].map fun y => [(0x6203, x.1, x.2), (0x6205, y.1, y.2)]
def Touch (r : Ram) : Prop := ∃ c ∈ squareCases, inCase c r
/-- each hammer is not in hand, or upright at height 5A or lower on the screen, or down at 6A or lower -/
def hamCases : List Case :=
  let h (b : Nat) : List Case := [[(b + 1, 0, 0)], [(b + 1, 1, 1), (b + 5, 0x5A, 255), (b + 10, 3, 3)], [(b + 1, 1, 1), (b + 5, 0x6A, 255), (b + 10, 6, 6)]]
  (h 0x6680).flatMap fun x => (h 0x6690).map fun y => x ++ y
def HamOk (r : Ram) : Prop := ∃ c ∈ hamCases, inCase c r

/-- a segment that may set the life flag to 0 and keeps the other cells of `o`; `dead`: it always does -/
def Cert.leadsD (c : Cert) (o : Nat → Bool) (dead : Bool) (K : List (Nat × AS)) : Bool := keptC (cls c.T 0x6200) && c.ns.flat.all fun W => !c.exit W || ((stoFree o W &&
  (bif dead then (match look W.sto 0x6200 with | some v => Nat.beq v.hi 0 | none => false) else lifeOk c.T W)) && K.any fun r => linkA c.T W r.2 && linkT c.T r.1 W.sto r.2.sto)
theorem seg_die {c : Cert} {R k : Nat} (hc : c.closed R k) (hm : c.d.masked = true) {o : Nat → Bool} (ho : ∀ a, o a = true → page a)
    (hk : c.keeps o = true) {dead : Bool} {K : List (Nat × AS)} (hl : c.leadsD o dead K = true) {A : AS} (hv : c.covers A = true)
    (hf : stoFree o A = true) (h62 : look A.sto 0x6200 = none) {s0 s : S} {n : Nat} {P : Ram → Prop} (hs : At R c.T s0 P A s)
    (h1 : ∀ r ∈ K, ∀ j, j ≤ n → ∀ s', At R r.1 s0 (fun r => ∃ m, P m ∧ (∀ a, o a = true → m a = r a) ∧ (r 0x6200 = 0 ∨ (dead = false ∧ r 0x6200 = m 0x6200))) r.2 s' → Ok j s') : Ok n s := by
  obtain ⟨ρ, hE, hs, hF, hp⟩ := hs
  have k1 := kept_cells ho hk hf hs
  refine Cert.start hc hm hv hE hs fun W hW hWx s' j hj hs' => ?_
  obtain ⟨l, hl', hW'⟩ := hW
  unfold Cert.leadsD at hl
  rw [Bool.and_eq_true] at hl
  have h3 := List.all_eq_true.1 hl.2 W (CT.find_flat hl' hW')
  rw [hWx] at h3
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h3
  obtain ⟨⟨h4, h5⟩, h6⟩ := h3
  have k2 := kept_cells ho hk h4 hs'
  have k4 : s'.m.ram 0x6200 = 0 ∨ (dead = false ∧ s'.m.ram 0x6200 = s.m.ram 0x6200) := by
    cases dead
    · rcases lifeOk_ok h5 hs' with h | h
      · exact .inl h
      · exact .inr ⟨rfl, by rw [h, hs.v 0x6200 (by decide) hl.1 h62]⟩
    · left
      simp only [cond] at h5
      split at h5
      · rename_i v hv
        have h7 := (hs'.cells 0x6200 (by decide)).1
        simp only [cellV, hv] at h7
        have h8 := h7.2.1
        rw [Nat.eq_of_beq_eq_true h5] at h8
        exact Nat.le_zero.1 h8
      · cases h5
  obtain ⟨r, hr, h7⟩ := List.any_eq_true.1 h6
  rw [Bool.and_eq_true] at h7
  obtain ⟨h8, h9⟩ := link_ok h7.2 h7.1 hs'
  exact h1 r hr j hj s' ⟨_, h8, h9, hF.reb hs', _, hp, fun a ha => by rw [k1 a ha, k2 a ha], k4⟩

/-! ### The start states of the segments -/
def topF : File V := ⟨.top, .top, .top, .top, .top, .top, .top, .top, .top, .top, .top, ⟨0,1,0,none⟩, ⟨0,1,0,none⟩, ⟨0,1,0,none⟩, ⟨0,1,0,none⟩, ⟨0,1,0,none⟩, ⟨0,1,0,none⟩, ⟨0,0x28,0,none⟩, .top, .top⟩
/-- what the handler has saved, top of stack first -/
def savedStk : List V := let f := ghF
  [f.yl, f.yh, f.xl, f.xh, f.l, f.h, f.e, f.d, f.c, f.b, xF.av f, f.a, gv 18 0 255, gv 19 0 255]
/-- a call of the program address `pc` from the handler, with these return addresses on the stack -/
def ent (pc : Nat) (stk : List Nat) (h : Sto) : AS := { pc := pc, f := topF, stk := stk.map V.k ++ savedStk, sto := h ++ [(maskCell, .k 0)] }
def aP (h : Sto) := ent 0x197A [0xD2, 0] h
def aJ := ent 0x1AC3 [0x83, 0x19, 0xD2, 0] []
def aK1 := ent 0x2853 [0x23, 0x1C, 0x83, 0x19, 0xD2, 0] []
/-- 2853 leaves 0, 1, 3 or 7 in A -/
def aJ1 : AS := { ent 0x1C23 [0x83, 0x19, 0xD2, 0] [] with f := { topF with a := ⟨0, 7, 0, none⟩ } }
def aK3 := ent 0x1DA6 [0x83, 0x19, 0xD2, 0] []
def aE1 := ent 0x1983 [0xD2, 0] []
def aR := ent 0x1998 [0xD2, 0] []
def aE2 := ent 0x19A7 [0xD2, 0] []
def aS := ent 0x19B3 [0xD2, 0] []
def aG (h : Sto) := ent 0x19B6 [0xD2, 0] h
def aX := ent 0x19B9 [0xD2, 0] []
def aF := ent 0x00D2 [] []

/-- certificates of the segments (`D`, `G`: one for each case), and the tables used to state the hypotheses on the other four -/
structure Parts where
  (H P K1 K3 E1 E2 S F : Cert)
  (D G : List (Case × Cert))
  (tJ tJ1 tR tX : Nat)

def both (a : Nat) : Bool := owned a || hitCell a
theorem both_page : ∀ a, both a = true → page a := by
  intro a h
  simp only [both, Bool.or_eq_true] at h
  rcases h with h | h
  · exact owned_page a h
  · exact hit_page a h
/-- all owned cells but 6200, which the hazards set to 0 when Jumpman is hit -/
def ownedE (a : Nat) : Bool := owned a && !Nat.beq a 0x6200
def bothE (a : Nat) : Bool := ownedE a || hitCell a
theorem bothE_page : ∀ a, bothE a = true → page a := by
  intro a h
  simp only [bothE, ownedE, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact owned_page a h.1
  · exact hit_page a h

/-- the hit record is empty -/
def noHitSto : Sto := [(0x6350, .k 0), (0x6345, .k 0)]

/-- The facts about a set of certificates that the kernel checks by evaluation. -/
structure Parts.Good (p : Parts) (R k : Nat) : Prop where
  cH : p.H.closed R k
  cP : p.P.closed R k
  cK1 : p.K1.closed R k
  cK3 : p.K3.closed R k
  cE1 : p.E1.closed R k
  cE2 : p.E2.closed R k
  cS : p.S.closed R k
  cF : p.F.closed R k
  cD : ∀ x ∈ p.D, x.2.closed R k
  cG : ∀ x ∈ p.G, x.2.closed R k
  masked : ([p.H, p.P, p.K1, p.K3, p.E1, p.E2, p.S, p.F].all fun c => c.d.masked) = true
  keeps : ([p.H, p.K1, p.K3, p.E1, p.E2, p.F].all fun c => c.keeps both) = true
  keepsP : p.P.keeps owned = true
  keepsS : p.S.keeps bothE = true
  sH : p.H.covers entryA = true
  sP : (hitCases.all fun h => p.P.covers (aP h)) = true
  sK1 : p.K1.covers aK1 = true
  sK3 : p.K3.covers aK3 = true
  sE1 : p.E1.covers aE1 = true
  sE2 : p.E2.covers aE2 = true
  sS : p.S.covers aS = true
  sF : p.F.covers aF = true
  lH : p.H.leads both [(p.P.T, aP [])] = true
  lP : p.P.leads2 owned [(p.F.T, aF)] [(p.tJ, aJ)] = true
  lK1 : p.K1.leads both [(p.tJ1, aJ1)] = true
  lK3 : p.K3.leads both [(p.E1.T, aE1)] = true
  lE1 : p.E1.leads both [(p.tR, aR)] = true
  lE2 : p.E2.leads both [(p.S.T, aS)] = true
  lS : p.S.leadsD bothE false [(p.S.T, aG [])] = true
  lF : (p.F.ns.flat.all fun W => !p.F.exit W || (stoFree both W && (isExit W && live p.F.T W))) = true
  /-- the squares: all cases, each entered from the table of `S`, and each deadly -/
  nD : p.D.map Prod.fst = squareCases
  gD : (p.D.all fun x => (caseOk p.S.T x.2.T aS x.1 && (x.2.d.masked && x.2.keeps bothE)) && (x.2.covers aS && x.2.leadsD bothE true [(p.S.T, aG [])])) = true
  /-- the hammer: all cases; no exit has the record of a hit on a square -/
  nG : p.G.map Prod.fst = hamCases
  gG : (p.G.all fun x => (caseOk p.S.T x.2.T (aG []) x.1 && (x.2.d.masked && x.2.keeps owned)) && (x.2.covers (aG noHitSto) && x.2.leads2 owned [(p.tX, aX)] [])) = true
  c1 : code (romb R) 0xDE = some (usAF, 0xDF)
  c2 : code (romb R) 0xDF = some (uRet, 0xE0)

/-- HYPOTHESES of the theorem below: what the four pieces of code for Jumpman, the hammer, the rivets and the timer do.  `I i` are properties
of the owned cells: `I 0` holds between two interrupts, the others at places inside the handler.  Each clause says: the piece, started
with its property, can only continue at the listed places, with the property that belongs there (and never ends the level). -/
structure Exact (p : Parts) (R : Nat) (I : Nat → Ram → Prop) : Prop where
  own : ∀ i, Of owned (I i)
  /-- the hazards may set the life flag 6200 to 0; Jumpman does not survive when he touches a square -/
  dead : ∀ m m', I 6 m → (∀ a, ownedE a = true → m a = m' a) → (m' 0x6200 = 0 ∨ (¬ Touch m ∧ m' 0x6200 = m 0x6200)) → I 7 m'
  ham : ∀ m, I 7 m → HamOk m
  /-- 1AC3: walking, climbing, jumping, taking a hammer -/
  J : ∀ s0 s n, At R p.tJ s0 (fun m => I 0 m ∧ NoHit m) aJ s → Safe R s0 n [(p.E1.T, fun m => I 5 m ∧ NoHit m, aE1), (p.K3.T, fun m => I 5 m ∧ NoHit m, aK3),
    (p.K1.T, fun m => I 1 m ∧ NoHit m, aK1)] → Ok n s
  /-- 1C23: after the test for a jump over a barrel -/
  J1 : ∀ s0 s n, At R p.tJ1 s0 (fun m => I 1 m ∧ NoHit m) aJ1 s → Safe R s0 n [(p.E1.T, fun m => I 5 m ∧ NoHit m, aE1), (p.K3.T, fun m => I 5 m ∧ NoHit m, aK3)] → Ok n s
  /-- 1998: hammer, rivets, falling -/
  Rv : ∀ s0 s n, At R p.tR s0 (fun m => I 5 m ∧ NoHit m) aR s → Safe R s0 n [(p.E2.T, fun m => I 6 m ∧ NoHit m, aE2)] → Ok n s
  /-- 19B9: end of the level, timer -/
  X : ∀ s0 s n, At R p.tX s0 (fun m => I 7 m ∧ HitAny m) aX s → Safe R s0 n [(p.F.T, fun m => I 0 m ∧ HitAny m, aF)] → Ok n s

theorem Safe.le {R s0 n m K} (h : Safe R s0 n K) (hm : m ≤ n) : Safe R s0 m K := fun r hr j hj => h r hr j (Nat.le_trans hj hm)
theorem At.imp {R T s0 A s} {P Q : Ram → Prop} (h : ∀ m, P m → Q m) (hs : At R T s0 P A s) : At R T s0 Q A s := by
  obtain ⟨ρ, h1, h2, h3, h4⟩ := hs; exact ⟨ρ, h1, h2, h3, h _ h4⟩

/-- known contents of a few cells may be added to the state -/
theorem At.add {R T s0 A s} {P : Ram → Prop} {h : Sto} (hs : At R T s0 P A s) (hc : (h.all fun p => !inStk p.1) = true)
    (hd : ∀ ρ, Env R T ρ → Sat R T ρ s0.sp A s → ∀ p ∈ h, p.2.den ρ (s.m.ram p.1)) : At R T s0 P { A with sto := h ++ A.sto } s := by
  obtain ⟨ρ, h1, h2, h3, h4⟩ := hs
  have hap : ∀ (l : Sto) (a : Nat), look (l ++ A.sto) a = match look l a with | some v => some v | none => look A.sto a := by
    intro l a
    induction l with
    | nil => rfl
    | cons p l ih => obtain ⟨b, v⟩ := p; simp only [List.cons_append, look]; cases Nat.beq a b <;> simp only [cond, ih]
  refine ⟨ρ, h1, { h2 with cells := ?_, sto := ?_, v := ?_ }, h3, h4⟩
  · intro a ha
    refine ⟨?_, (h2.cells a ha).2⟩
    have := (h2.cells a ha).1
    unfold cellV at this ⊢
    simp only [hap]
    cases hl : look h a with
    | none => exact this
    | some v => exact hd ρ h1 h2 _ (look_mem hl)
  · intro a ha
    simp only [hap]
    cases hl : look h a with
    | none => exact h2.sto a ha
    | some v => have := List.all_eq_true.1 hc _ (look_mem hl); simp only [ha] at this; cases this
  · intro a ha hk hl
    simp only [hap] at hl
    cases hl' : look h a with
    | none => rw [hl'] at hl; exact h2.v a ha hk hl
    | some v => rw [hl'] at hl; cases hl

section
variable {p : Parts} {R k : Nat} {I : Nat → Ram → Prop}

/-- the end of the handler -/
def AtEnd (p : Parts) (R : Nat) (I : Nat → Ram → Prop) (s0 s : S) : Prop :=
  ∃ W ρ, isExit W = true ∧ (p.F.mem W ∧ p.F.exit W = true) ∧ Sat R p.F.T ρ s0.sp W s ∧ Fr R s0.sp s0 ρ ∧ I 0 s.m.ram ∧ HitAny s.m.ram

theorem of_and {P Q : Ram → Prop} (hP : Of owned P) (hQ : Of hitCell Q) : Of both (fun m => P m ∧ Q m) := by
  intro r r' h ⟨h1, h2⟩
  refine ⟨hP _ _ (fun a ha => h a ?_) h1, hQ _ _ (fun a ha => h a ?_) h2⟩ <;> simp only [both, ha, Bool.or_true, Bool.true_or]

/-- One interrupt. -/
theorem handler (g : p.Good R k) (x : Exact p R I) {s0 s : S} {n : Nat} (hs : At R p.H.T s0 (fun m => I 0 m ∧ HitAny m) entryA s)
    (he : ∀ j, j ≤ n → ∀ s', AtEnd p R I s0 s' → Ok j s') : Ok n s := by
  have hmk := g.masked; have hkp := g.keeps
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hmk hkp
  obtain ⟨m1, m2, m3, m5, m6, m7, m9, m8⟩ := hmk
  obtain ⟨k1, k2, k4, k5, k7, k6⟩ := hkp
  have hsF : Safe R s0 n [(p.F.T, fun m => I 0 m ∧ HitAny m, aF)] := by
    intro r hr j hj s hs
    rw [List.mem_singleton.1 hr] at hs
    simp only at hs
    obtain ⟨ρ, hE, hs, hF, hp⟩ := hs
    have h1 := kept_cells both_page k6 (A := aF) (by decide) hs
    refine Cert.start g.cF m8 g.sF hE hs fun W hW hWx s' i hi hs' => ?_
    obtain ⟨l, hl, hW'⟩ := hW
    have h2 := List.all_eq_true.1 g.lF W (CT.find_flat hl hW')
    rw [hWx] at h2
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h2
    have h3 := kept_cells both_page k6 h2.1 hs'
    have h4 : I 0 s'.m.ram ∧ HitAny s'.m.ram := of_and (x.own 0) hitAny_of s.m.ram s'.m.ram (fun a ha => by rw [h1 a ha, h3 a ha]) hp
    exact he i (by omega) s' ⟨W, ρ, h2.2.1, ⟨⟨l, hl, hW'⟩, hWx⟩, hs', hF, h4.1, h4.2⟩
  have hsX : Safe R s0 n [(p.tX, fun m => I 7 m ∧ HitAny m, aX)] := by
    intro r hr j hj s hs
    rw [List.mem_singleton.1 hr] at hs
    exact x.X s0 s j hs (hsF.le hj)
  -- 19B6: enemies against the hammer, one certificate for each case
  have hsG : ∀ j, j ≤ n → ∀ s, At R p.S.T s0 (fun m => I 7 m ∧ NoHit m) (aG []) s → Ok j s := by
    intro j hj s hs
    have hp : I 7 s.m.ram ∧ NoHit s.m.ram := by obtain ⟨_, _, _, _, h⟩ := hs; exact h
    obtain ⟨c, hc, hin⟩ := x.ham _ hp.1
    rw [← g.nG] at hc
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hc
    have h1 := List.all_eq_true.1 g.gG y hy
    simp only [Bool.and_eq_true] at h1
    obtain ⟨⟨h2, h3, h4⟩, h5, h6⟩ := h1
    have hs1 := (hs.case h2 hin).add (h := noHitSto) (by decide) (by
      intro ρ _ _ q hq
      simp only [noHitSto, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [hp.2.1]; exact V.den_k _ _
      · rw [hp.2.2]; exact V.den_k _ _)
    refine seg_hit (g.cG y hy) h3 owned_page h4 h6 h5 (by decide) (by decide) hs1 ?_ ?_
    · intro r hr i hi s' hs'
      rw [List.mem_singleton.1 hr] at hs'
      refine hsX _ (List.mem_singleton.2 rfl) i (by omega) s' (hs'.imp fun m hm => ⟨?_, hm.2⟩)
      obtain ⟨⟨m', hm', h7, h8⟩, _⟩ := hm
      exact x.own 7 _ _ h7 hm'.1
    · intro r hr; cases hr
  -- 19B3: enemies against Jumpman
  have hsS : ∀ j, j ≤ n → ∀ s, At R p.S.T s0 (fun m => I 6 m ∧ NoHit m) aS s → Ok j s := by
    intro j hj s hs
    have ofE : ∀ {m m' : Ram}, (∀ a, bothE a = true → m a = m' a) → (∀ a, ownedE a = true → m a = m' a) ∧ (NoHit m → NoHit m') := by
      intro m m' h
      exact ⟨fun a ha => h a (by simp only [bothE, ha, Bool.true_or]), fun hn => noHit_of _ _ (fun a ha => h a (by simp only [bothE, ha, Bool.or_true])) hn⟩
    by_cases ht : Touch s.m.ram
    · obtain ⟨c, hc, hin⟩ := ht
      rw [← g.nD] at hc
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hc
      have h1 := List.all_eq_true.1 g.gD y hy
      simp only [Bool.and_eq_true] at h1
      obtain ⟨⟨h2, h3, h4⟩, h5, h6⟩ := h1
      refine seg_die (g.cD y hy) h3 bothE_page h4 h6 h5 (by decide) (by decide) (hs.case h2 hin) ?_
      intro r hr i hi s' hs'
      rw [List.mem_singleton.1 hr] at hs'
      refine hsG i (by omega) s' (hs'.imp fun m hm => ?_)
      obtain ⟨m', hm', h7, h8⟩ := hm
      refine ⟨x.dead m' m hm'.1 (ofE h7).1 (.inl ?_), (ofE h7).2 hm'.2⟩
      rcases h8 with h8 | h8
      · exact h8
      · cases h8.1
    · have hs2 : At R p.S.T s0 (fun m => (I 6 m ∧ NoHit m) ∧ ¬ Touch m) aS s := by
        obtain ⟨ρ, a1, a2, a3, a4⟩ := hs; exact ⟨ρ, a1, a2, a3, a4, ht⟩
      refine seg_die g.cS m9 bothE_page g.keepsS g.lS g.sS (by decide) (by decide) hs2 ?_
      intro r hr i hi s' hs'
      rw [List.mem_singleton.1 hr] at hs'
      refine hsG i (by omega) s' (hs'.imp fun m hm => ?_)
      obtain ⟨m', hm', h7, h8⟩ := hm
      refine ⟨x.dead m' m hm'.1.1 (ofE h7).1 ?_, (ofE h7).2 hm'.1.2⟩
      rcases h8 with h8 | h8
      · exact .inl h8
      · exact .inr ⟨hm'.2, h8.2⟩
  have hsE2 : Safe R s0 n [(p.E2.T, fun m => I 6 m ∧ NoHit m, aE2)] := by
    intro r hr j hj s hs
    rw [List.mem_singleton.1 hr] at hs
    refine seg_keep g.cE2 m7 both_page k7 (of_and (x.own 6) noHit_of) g.lE2 g.sE2 (by decide) hs ?_
    intro r hr i hi s' hs'
    rw [List.mem_singleton.1 hr] at hs'
    exact hsS i (by omega) s' hs'
  have hsR : Safe R s0 n [(p.tR, fun m => I 5 m ∧ NoHit m, aR)] := by
    intro r hr j hj s hs
    rw [List.mem_singleton.1 hr] at hs
    exact x.Rv s0 s j hs (hsE2.le hj)
  have hsE1 : ∀ j, j ≤ n → ∀ s, At R p.E1.T s0 (fun m => I 5 m ∧ NoHit m) aE1 s → Ok j s := by
    intro j hj s hs
    refine seg_keep g.cE1 m6 both_page k5 (of_and (x.own 5) noHit_of) g.lE1 g.sE1 (by decide) hs ?_
    intro r hr i hi s' hs'
    rw [List.mem_singleton.1 hr] at hs'
    exact hsR _ (List.mem_singleton.2 rfl) i (by omega) s' hs'
  have hsK3 : ∀ j, j ≤ n → ∀ s, At R p.K3.T s0 (fun m => I 5 m ∧ NoHit m) aK3 s → Ok j s := by
    intro j hj s hs
    refine seg_keep g.cK3 m5 both_page k4 (of_and (x.own 5) noHit_of) g.lK3 g.sK3 (by decide) hs ?_
    intro r hr i hi s' hs'
    rw [List.mem_singleton.1 hr] at hs'
    exact hsE1 i (by omega) s' hs'
  have hsK1 : ∀ j, j ≤ n → ∀ s, At R p.K1.T s0 (fun m => I 1 m ∧ NoHit m) aK1 s → Ok j s := by
    intro j hj s hs
    refine seg_keep g.cK1 m3 both_page k2 (of_and (x.own 1) noHit_of) g.lK1 g.sK1 (by decide) hs ?_
    intro r hr i hi s' hs'
    rw [List.mem_singleton.1 hr] at hs'
    refine x.J1 s0 s' i hs' ?_
    intro r hr i' hi' s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hsE1 i' (by omega) s hs
    · exact hsK3 i' (by omega) s hs
  have hsP : ∀ j, j ≤ n → ∀ s, At R p.P.T s0 (fun m => I 0 m ∧ HitAny m) (aP []) s → Ok j s := by
    intro j hj s hs
    have h0 : HitAny s.m.ram := by obtain ⟨_, _, _, _, h⟩ := hs; exact h.2
    obtain ⟨h, hh, h0⟩ := h0
    have hst : (hitCases.all fun h => h.all fun p => !inStk p.1) = true := by decide +kernel
    have hsf : (hitCases.all fun h => stoFree owned (aP h)) = true := by decide +kernel
    have hsl : ∀ h ∈ hitCases, look (aP h).sto 0x6200 = none := by
      intro h hh
      have h2 := stoFree_ok (List.all_eq_true.1 hsf h hh) (a := 0x6200) (by decide)
      exact h2
    have h1 := hs.add (h := h) (List.all_eq_true.1 hst h hh) (fun ρ _ _ => hit_den hh h0 ρ)
    refine seg_hit g.cP m2 owned_page g.keepsP g.lP (List.all_eq_true.1 g.sP h hh) (List.all_eq_true.1 hsf h hh) (hsl h hh) h1 ?_ ?_
    · intro r hr i hi s' hs'
      rw [List.mem_singleton.1 hr] at hs'
      refine hsF _ (List.mem_singleton.2 rfl) i (by omega) s' (hs'.imp fun m hm => ⟨?_, hm.2⟩)
      obtain ⟨⟨m', hm', h2, _⟩, _⟩ := hm
      exact x.own 0 _ _ h2 hm'.1
    · intro r hr i hi s' hs'
      rw [List.mem_singleton.1 hr] at hs'
      refine x.J s0 s' i (hs'.imp fun m hm => ⟨?_, hm.2⟩) ?_
      · obtain ⟨⟨m', hm', h2, _⟩, _⟩ := hm
        exact x.own 0 _ _ h2 hm'.1
      intro r hr i' hi' s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact hsE1 i' (by omega) s hs
      · exact hsK3 i' (by omega) s hs
      · exact hsK1 i' (by omega) s hs
  refine seg_keep g.cH m1 both_page k1 (of_and (x.own 0) hitAny_of) g.lH g.sH (by decide) hs ?_
  intro r hr i hi s' hs'
  rw [List.mem_singleton.1 hr] at hs'
  exact hsP i hi s' hs'

theorem regsIn {R T ρ b} {A : AS} {s : S} (hc : A.closed = true) (hs : Sat R T ρ b A s) : RegsIn s := by
  simp only [AS.closed, Bool.and_eq_true] at hc
  obtain ⟨_, ⟨hreg, _⟩, _, _, hpc⟩ := hc
  simp only [regsOk, Bool.and_eq_true, bitR, Nat.ble_eq] at hreg
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, _⟩ := hreg
  simp only [xfKept, Bool.and_eq_true, Nat.ble_eq] at r1
  have h : ∀ q n, (A.f.get q).hi ≤ n → s.f.get q < n + 1 := fun q n h => Nat.lt_succ_of_le (Nat.le_trans (hs.f q).2.1 h)
  exact ⟨h .sf 1 r2, h .zf 1 r3, h .hf 1 r4, h .pf 1 r5, h .nf 1 r6, h .cy 1 r7, h .xf 40 r1.1, by rw [hs.pc]; exact blt_iff.1 hpc⟩
end
end DK
