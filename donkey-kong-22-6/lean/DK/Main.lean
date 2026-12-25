import DK.Timer
/-! The main loop in its three phases (before the bonus life, while it is being given, after it), the start states, and the theorem.  All facts
about the ROM come in through `Parts.Good`, `XGood`, `MGood` and `StepGood`, which the kernel checks by evaluation, and through the named
hypotheses `Movement`. -/
namespace DK

/-! ### The main loop -/
def mcell (a : Nat) : Bool := both a && !phCell a
theorem mcell_page : ∀ a, mcell a = true → page a := by
  intro a h; simp only [mcell, Bool.and_eq_true] at h; exact both_page a h.1
/-- the table of `F` (end of the interrupt) with the ranges that the main loop `M` has for lives and bonus flag: the interrupt does not change them -/
def phT (F M : Nat) : Nat :=
  setG (setG F 0x6228 (0x30000 + 256 * (gl M 0x6228 / 256 % 256) + gl M 0x6228 % 256)) 0x622D (0x30000 + 256 * (gl M 0x622D / 256 % 256) + gl M 0x622D % 256)

/-- The checks for one phase `M` of the main loop. -/
structure MGood (p : Parts) (M : Cert) (R k : Nat) : Prop where
  cM : M.closed R k
  keep : M.keeps mcell = true
  lM : linkT M.T p.H.T [] [] = true
  lF : (p.F.ns.flat.all fun W => !p.F.exit W || linkT (phT p.F.T M.T) M.T W.sto []) = true
  ph : (Nat.ble (cls M.T 0x6228) 3 && (Nat.ble (cls M.T 0x622D) 3 && (Nat.beq (cls p.F.T 0x6228) 3 && Nat.beq (cls p.F.T 0x622D) 3))) = true
  fM : (M.ns.flat.all fun W => stoFree mcell W) = true
  self : linkT M.T M.T [] [] = true

section
variable {p : Parts} {M : Cert} {R k : Nat} {I : Nat → Ram → Prop}

theorem of_andM {P Q : Ram → Prop} (hP : Of ownedM P) (hQ : Of hitCell Q) : Of mcell (fun m => P m ∧ Q m) := by
  intro r r' h ⟨h1, h2⟩
  refine ⟨hP _ _ (fun a ha => h a ?_) h1, hQ _ _ (fun a ha => h a ?_) h2⟩
  · simp only [ownedM, Bool.and_eq_true] at ha
    simp only [mcell, both, ha.1, ha.2, Bool.true_or, Bool.and_true]
  · have hp : phCell a = false := by
      cases hc : phCell a
      · rfl
      · simp only [phCell, Bool.or_eq_true] at hc
        rcases hc with hc | hc <;> · rw [Nat.eq_of_beq_eq_true hc] at ha; revert ha; decide
    simp only [mcell, both, ha, hp, Bool.or_true, Bool.not_false, Bool.and_true]

/-- An interrupt in a closed state of the main loop: the main loop goes on in the same state. -/
theorem one_int (g : p.Good R k) (mg : MGood p M R k) (x : ∀ v, Exact p R (fun i r => I i r ∧ Ph v r)) {A : AS} {s : S} {ρ : Nat → Nat} {n : Nat}
    (hc : A.closed = true) (hs : Sat R M.T ρ 0x6C00 A s) (hi : I 0 s.m.ram) (hh : HitAny s.m.ram)
    (hk : ∀ j, j < n → ∀ s3 ρ', Env R M.T ρ' → Sat R M.T ρ' 0x6C00 A s3 → I 0 s3.m.ram → HitAny s3.m.ram → Ok j s3) : Ok n (nmi s) := by
  have hkp := g.keeps
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hkp
  obtain ⟨k1, _⟩ := hkp
  obtain ⟨e1, e2, e3⟩ := nmi_ok mg.lM hc hs
  have h4 := kept_cells both_page k1 (A := entryA) (by decide) e2
  have x := x (s.m.ram 0x6228, s.m.ram 0x622D)
  have h5 : (I 0 (nmi s).m.ram ∧ Ph (s.m.ram 0x6228, s.m.ram 0x622D) (nmi s).m.ram) ∧ HitAny (nmi s).m.ram := by
    refine of_and (x.own 0) hitAny_of s.m.ram _ (fun a ha => ?_) ⟨⟨hi, rfl, rfl⟩, hh⟩
    have := both_page a ha; unfold page at this
    rw [h4 a ha]; exact (reb_ram (by omega) (by omega)).symm
  refine handler g x (s0 := s) ⟨_, e1, e2, e3, h5⟩ ?_
  intro j hj s2 ⟨W, ρ2, w1, ⟨⟨l, hl, hW⟩, hex⟩, w3, w4, ⟨w5, v1, v2⟩, w6⟩
  -- the values of the two phase cells are those from before the interrupt
  have hsto : A.sto = [] := by
    simp only [AS.closed, Bool.and_eq_true] at hc
    exact List.isEmpty_iff.1 hc.2.2.1
  have hph := mg.ph
  simp only [Bool.and_eq_true] at hph
  obtain ⟨q1, q2, q3, q4⟩ := hph
  have r1 : gl M.T 0x6228 % 256 ≤ s.m.ram 0x6228 ∧ s.m.ram 0x6228 ≤ gl M.T 0x6228 / 256 % 256 := by
    have := (hs.cells 0x6228 (by decide)).1
    rw [hsto] at this; exact base_range this (no_choice (Nat.le_of_ble_eq_true q1))
  have r2 : gl M.T 0x622D % 256 ≤ s.m.ram 0x622D ∧ s.m.ram 0x622D ≤ gl M.T 0x622D / 256 % 256 := by
    have := (hs.cells 0x622D (by decide)).1
    rw [hsto] at this; exact base_range this (no_choice (Nat.le_of_ble_eq_true q2))
  have hlF := List.all_eq_true.1 g.lF W (CT.find_flat hl hW)
  have hlM := List.all_eq_true.1 mg.lF W (CT.find_flat hl hW)
  rw [hex] at hlF hlM
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hlF hlM
  have w7 : Sat R (phT p.F.T M.T) ρ2 s.sp W s2 := by
    refine setG_sat (setG_sat w3 (by decide) (by decide) (Nat.eq_of_beq_eq_true q3) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (stoFree_ok hlF.1 (by decide)) ?_)
      (by decide) (by decide) ?_ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (stoFree_ok hlF.1 (by decide)) ?_
    · rw [v1]; exact r1
    · unfold cls
      rw [setG_ne (by omega) (by decide) (by decide) (by decide)]; exact Nat.eq_of_beq_eq_true q4
    · rw [v2]; exact r2
  refine ret_ok g.c1 g.c2 w1 w3 w4 (regsIn hc hs) (live_ok hlF.2.2 w3) ?_
  intro j' hj' s3 hB
  obtain ⟨b1, b2⟩ := back_ok hlM hc hs w7 w4 hB
  refine hk j' (by omega) s3 _ b1 b2 ?_ ?_
  · rw [hB.ram]; exact w5
  · rw [hB.ram]; exact w6

/-- The main loop with interrupts at any point where they are enabled. -/
theorem main_loop (g : p.Good R k) (mg : MGood p M R k) (o : Of ownedM (I 0)) (x : ∀ v, Exact p R (fun i r => I i r ∧ Ph v r))
    (hx : ∀ W, M.mem W → M.exit W = true → ∀ n s ρ, Env R M.T ρ → Sat R M.T ρ 0x6C00 W s → I 0 s.m.ram → HitAny s.m.ram → Ok n s) :
    ∀ n A s ρ, Env R M.T ρ → Sat R M.T ρ 0x6C00 A s → I 0 s.m.ram → HitAny s.m.ram → stoFree mcell A = true →
      (∃ k' t, go R M.T M.d k' A = some t ∧ ∀ A', Tr.Mem t A' → M.covers A' = true) → Ok n s := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro A s ρ hE hs hi hh hf ⟨k', t, hgo, hcov⟩
  have h1 := kept_cells mcell_page mg.keep hf hs
  have move : ∀ r : Ram, (∀ a, mcell a = true → r a = ρ a) → I 0 r ∧ HitAny r := fun r hr =>
    of_andM o hitAny_of s.m.ram r (fun a ha => by rw [h1 a ha, hr a ha]) ⟨hi, hh⟩
  refine (run_ok hE ?_ k' (Nat.le_refl n) hs hcov).2 hgo ?_
  · intro _ A' s' m k2 t2 hm hs' hc hgo2 hcov2 _
    have hsto : A'.sto = [] := by
      simp only [AS.closed, Bool.and_eq_true] at hc
      exact List.isEmpty_iff.1 hc.2.2.1
    have hf' : stoFree mcell A' = true := by unfold stoFree; rw [hsto]; rfl
    have h2 := move _ (kept_cells mcell_page mg.keep hf' hs')
    exact one_int g mg x hc hs' h2.1 h2.2 fun j hj s3 ρ' b1 b2 b3 b4 => ih j (by omega) A' s3 ρ' b1 b2 b3 b4 hf' ⟨k2, t2, hgo2, hcov2⟩
  · intro A' s' j hj hhit hsat
    have hv := hcov A' hhit.mem
    unfold Cert.covers at hv
    split at hv
    case h_2 => cases hv
    rename_i l hl
    obtain ⟨W, hW, hsub⟩ := List.any_eq_true.1 hv
    have hpc : A'.pc = W.pc := by
      unfold AS.sub at hsub
      rw [Bool.and_eq_true] at hsub
      exact Nat.eq_of_beq_eq_true hsub.1
    have hmem : M.mem W := ⟨l, by rw [← hpc]; exact hl, hW⟩
    have hfW := List.all_eq_true.1 mg.fM W (CT.find_flat hl hW)
    have hsW := AS.sub_ok hsub hsat
    have h2 := move _ (kept_cells mcell_page mg.keep hfW hsW)
    have hnode := mg.cM W hmem
    unfold Cert.node at hnode
    cases hex : M.exit W
    · rw [hex, Bool.false_or] at hnode
      split at hnode
      case h_2 => cases hnode
      rename_i t' ht'
      exact ih j hj W s' ρ hE hsW h2.1 h2.2 hfW ⟨k, t', ht', fun A' h => Tr.all_ok h hnode⟩
    · exact hx W hmem hex j s' ρ hE hsW h2.1 h2.2

/-- The main loop from any state that its certificate covers. -/
theorem main_from (g : p.Good R k) (mg : MGood p M R k) (o : Of ownedM (I 0)) (x : ∀ v, Exact p R (fun i r => I i r ∧ Ph v r))
    (hx : ∀ W, M.mem W → M.exit W = true → ∀ n s ρ, Env R M.T ρ → Sat R M.T ρ 0x6C00 W s → I 0 s.m.ram → HitAny s.m.ram → Ok n s)
    {A : AS} (hv : M.covers A = true) {n : Nat} {s : S} {ρ : Nat → Nat} (hE : Env R M.T ρ) (hs : Sat R M.T ρ 0x6C00 A s) (hi : I 0 s.m.ram) (hh : HitAny s.m.ram) :
    Ok n s := by
  unfold Cert.covers at hv
  split at hv
  case h_2 => cases hv
  rename_i l hl
  obtain ⟨W, hW, hsub⟩ := List.any_eq_true.1 hv
  have hpc : A.pc = W.pc := by
    unfold AS.sub at hsub
    rw [Bool.and_eq_true] at hsub
    exact Nat.eq_of_beq_eq_true hsub.1
  have hmem : M.mem W := ⟨l, by rw [← hpc]; exact hl, hW⟩
  have hfW := List.all_eq_true.1 mg.fM W (CT.find_flat hl hW)
  have hsW := AS.sub_ok hsub hs
  have hnode := mg.cM W hmem
  unfold Cert.node at hnode
  cases hex : M.exit W
  · rw [hex, Bool.false_or] at hnode
    split at hnode
    case h_2 => cases hnode
    rename_i t' ht'
    exact main_loop g mg o x hx n W s ρ hE hsW hi hh hfW ⟨k, t', ht', fun A' h => Tr.all_ok h hnode⟩
  · exact hx W hmem hex n s ρ hE hsW hi hh
end

/-! ### The bonus life -/
/-- 0378: the bonus life has just been noted, A = 1 -/
def aB : AS := { pc := 0x378, f := { topF with a := .k 1 }, stk := [.k 0xCD, .k 2], sto := [] }
/-- 037C: it has been counted -/
def aC : AS := { pc := 0x37C, f := { topF with a := .k 1 }, stk := [.k 0xCD, .k 2], sto := [] }
/-- 02BD: top of the main loop, any registers -/
def aM : AS := { pc := 0x2BD, f := topF, stk := [], sto := [] }

/-- The checks for the one instruction that leads from the exit of phase `A` to the start `E` of phase `B`.  It is executed with the table `T'`,
in which the cell that it writes is followed exactly. -/
structure StepGood (A B : Cert) (T' : Nat) (h : Sto) (E : AS) (R : Nat) : Prop where
  step : (A.ns.flat.all fun W => !A.exit W || ((W.closed && (live A.T W && (!Nat.beq W.pc goal && (linkA A.T W { W with sto := h } && linkT A.T T' W.sto h)))) &&
    match astep R T' { W with sto := h } with
    | some l => l.all fun r => stoFree mcell r.2 && (linkA T' r.2 E && linkT T' B.T r.2.sto E.sto)
    | none => false)) = true
  keep : allP (fun a => !mcell a || keptC (cls T' a)) = true
  cov : B.covers E = true

section
variable {p : Parts} {A B : Cert} {R k T' : Nat} {st : Sto} {E : AS} {I : Nat → Ram → Prop}
theorem step_ok (g : p.Good R k) (ma : MGood p A R k) (o : Of ownedM (I 0)) (x : ∀ v, Exact p R (fun i r => I i r ∧ Ph v r)) (sg : StepGood A B T' st E R)
    (hk : ∀ n s ρ, Env R B.T ρ → Sat R B.T ρ 0x6C00 E s → I 0 s.m.ram → HitAny s.m.ram → Ok n s) {W : AS} (hm : A.mem W) (hex : A.exit W = true) :
    ∀ n s ρ, Env R A.T ρ → Sat R A.T ρ 0x6C00 W s → I 0 s.m.ram → HitAny s.m.ram → Ok n s := by
  obtain ⟨l, hl, hW⟩ := hm
  have h := List.all_eq_true.1 sg.step W (CT.find_flat hl hW)
  rw [hex] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hc, hlv, hg, hA, hT⟩, hst⟩ := h
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro s ρ hE hs hi hh
  cases n with
  | zero => trivial
  | succ n =>
  refine ⟨.inl (live_ok hlv hs), fun _ => ⟨by rw [hs.pc]; exact Nat.ne_of_beq_eq_false hg, fun s' hn => ?_⟩⟩
  obtain ⟨e1, e2⟩ := link_ok (A' := { W with sto := st }) hT hA hs
  split at hst
  case h_2 => cases hst
  rename_i l' hl'
  rcases astep_ok e1 e2 hl' hn with ⟨r, hr, _, hs'⟩ | ⟨_, _, rfl⟩
  · have h1 := List.all_eq_true.1 hst r hr
    simp only [Bool.and_eq_true] at h1
    obtain ⟨f1, f2, f3⟩ := h1
    obtain ⟨g1, g2⟩ := link_ok f3 f2 hs'
    have h2 : I 0 s'.m.ram ∧ HitAny s'.m.ram := by
      refine of_andM o hitAny_of s.m.ram _ (fun a ha => ?_) ⟨hi, hh⟩
      have h3 := kept_cells (c := { A with T := T' }) mcell_page sg.keep f1 hs'
      have := mcell_page a ha; unfold page at this
      rw [h3 a ha]; exact (reb_ram (by omega) (by omega)).symm
    exact hk n s' _ g1 g2 h2.1 h2.2
  · exact one_int g ma x hc hs hi hh fun j hj s3 ρ' a1 a2 a3 a4 => ih j (by omega) s3 ρ' a1 a2 a3 a4
end

/-! ### Start states -/
/-- every cell of the RAM and of the picture has a value that the table `T` allows -/
def Fits (T : Nat) (r : Ram) : Prop := ∀ a, isCell a = true → r a < 256 ∧ (choiceC (cls T a) = false → gl T a % 256 ≤ r a ∧ r a ≤ gl T a / 256 % 256) ∧ Extra T a (r a)
/-- the main loop is at its top (02BD), with an empty stack and any registers -/
structure AtTop (R T : Nat) (s : S) : Prop where
  rom : s.m.rom = R
  pc : s.pc = 0x2BD
  sp : s.sp = 0x6C00
  regs : ∀ q, s.f.get q ≤ (topF.get q).hi
  fits : Fits T s.m.ram

theorem AtTop.sat {R T : Nat} {s : S} (h : AtTop R T s) (hT : linkT T T [] [] = true) : Env R T (reb R s.m.ram s.m.ram) ∧ Sat R T (reb R s.m.ram s.m.ram) 0x6C00 aM s := by
  have hr : ∀ a, isCell a = true → reb R s.m.ram s.m.ram a = s.m.ram a := by
    intro a ha
    have : 0x4000 ≤ a ∧ a < 0x10000 := by
      simp only [isCell, Bool.or_eq_true] at ha
      rcases ha with ha | ha
      · have := isRam_iff.1 ha; omega
      · have := Nat.eq_of_beq_eq_true ha; unfold maskCell at this; omega
    exact reb_ram this.1 this.2
  refine ⟨linkT_env hT, { rom := h.rom, pc := h.pc, f := ?_, sp := h.sp, len := Nat.zero_le _, b1 := by decide, b2 := by decide, top := ?_, stk := trivial, cells := ?_, sto := fun _ _ => rfl, v := ?_, ex := ?_ }⟩
  · intro q
    have h1 := h.regs q
    cases q <;> exact ⟨Nat.zero_le _, h1, Nat.and_zero _, fun e he => by cases he⟩
  · intro a h1 h2; omega
  · intro a ha
    obtain ⟨h1, h2, h3⟩ := h.fits a ha
    exact ⟨base_ok h2 h1 (fun _ => hr a ha) h3, h1⟩
  · intro a ha _ _; exact (hr a (isCell_ram ha)).symm
  · intro a ha; exact (h.fits a ha).2.2

/-- The state in which the game starts to play level 22, screen 6: top of the main loop, the timer as the game sets it, no hammer hit under way,
and the cells of the RAM as in the table of the phase (`T`: before or after the bonus life). -/
structure Start (R T : Nat) (s : S) : Prop where
  top : AtTop R T s
  timer : Tm 0 s.m.ram
  noHit : NoHit s.m.ram

theorem NoHit.any {r : Ram} (h : NoHit r) : HitAny r := by
  refine ⟨[(0x6350, .k 0), (0x6345, .k 0)], List.mem_cons_self, fun q hq => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · simp only [h.1]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · simp only [h.2]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- All checks that the kernel does by evaluation. -/
structure AllGood (p : Parts) (A B C : Cert) (R k kx : Nat) : Prop where
  g : p.Good R k
  x : XGood p R kx
  a : MGood p A R k
  b : MGood p B R k
  c : MGood p C R k
  ab : StepGood A B (setG A.T 0x622D 0x10100) [] aB R
  bc : StepGood B C (setG B.T 0x6228 0x10701) [(0x6228, ⟨1, 6, 0, none⟩)] aC R
  last : (C.ns.flat.all fun W => !C.exit W) = true
  topA : A.covers aM = true
  topC : C.covers aM = true

theorem never {p : Parts} {A B C : Cert} {R k kx : Nat} (h : AllGood p A B C R k kx) {M : Nat → Nat → Ram → Prop} (mv : Movement p R M)
    {s : S} (hs : Start R A.T s ∨ Start R C.T s) (h0 : M 0 0 s.m.ram) (n : Nat) : Ok n s := by
  have x := fun v => mv.exact h.x v
  have o : Of ownedM (Inv M 0) := mv.ownInv
  have okC : ∀ E, C.covers E = true → ∀ n s ρ, Env R C.T ρ → Sat R C.T ρ 0x6C00 E s → Inv M 0 s.m.ram → HitAny s.m.ram → Ok n s := by
    intro E hv n s ρ e1 e2 e3 e4
    refine main_from h.g h.c o x (fun W ⟨l, hl, hW⟩ hex => ?_) hv e1 e2 e3 e4
    have := List.all_eq_true.1 h.last W (CT.find_flat hl hW)
    rw [hex] at this; cases this
  have okB : ∀ E, B.covers E = true → ∀ n s ρ, Env R B.T ρ → Sat R B.T ρ 0x6C00 E s → Inv M 0 s.m.ram → HitAny s.m.ram → Ok n s :=
    fun E hv n s ρ e1 e2 e3 e4 => main_from h.g h.b o x (fun _ hm hex => step_ok h.g h.b o x h.bc (okC _ h.bc.cov) hm hex) hv e1 e2 e3 e4
  rcases hs with hs | hs
  · obtain ⟨e1, e2⟩ := hs.top.sat h.a.self
    exact main_from h.g h.a o x (fun _ hm hex => step_ok h.g h.a o x h.ab (okB _ h.ab.cov) hm hex) h.topA e1 e2 ⟨0, ⟨h0, fun h => by cases h⟩, hs.timer⟩ hs.noHit.any
  · obtain ⟨e1, e2⟩ := hs.top.sat h.c.self
    exact okC _ h.topC n s _ e1 e2 ⟨0, ⟨h0, fun h => by cases h⟩, hs.timer⟩ hs.noHit.any
end DK
