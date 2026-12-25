import DK.Chain
/-!
# The bonus timer of level 22 (piece X, 19B9 to 00D2)

On level 22 the timer goes through one fixed sequence of states, one per play frame, whatever Jumpman does: 4 times 212 frames until the
bonus is used up, one frame, 256 frames of grace; from then on a Jumpman who is not in a jump or fall dies.  `clock i` is the state
of the four timer cells after `i` play frames.  `xOk` runs the machine code of piece X from one of these states, for all contents of
the other cells, and compares the result with the next one.
-/
namespace DK

/-- one frame: 62B1 (bonus), 62B4 (counter), 6386 (stage), 6387 (grace counter) -/
structure Clock where
  (bonus count stage grace : Nat)
def Clock.next (c : Clock) : Clock :=
  -- first the stage of the time-out, then the counter
  let g := match c.stage with
    | 1 => (2, 0)
    | 2 => let d := (c.grace + 255) % 256; bif Nat.beq d 0 then (3, d) else (2, d)
    | s => (s, c.grace)
  let n := (c.count + 255) % 256
  bif Nat.beq n 0 then
    let b := (c.bonus + 255) % 256
    ⟨b, 212, bif Nat.beq b 0 then 1 else g.1, g.2⟩
  else ⟨c.bonus, n, g.1, g.2⟩
/-- 62B3 holds the length of a bonus step, 212 on this level -/
def Clock.sto (c : Clock) : Sto := [(0x62B1, .k c.bonus), (0x62B4, .k c.count), (0x6386, .k c.stage), (0x6387, .k c.grace), (0x62B3, .k 212)]
def clock0 : Clock := ⟨4, 212, 0, 0⟩
def clocks : Nat → Clock → List Clock
  | 0, _ => []
  | n + 1, c => c :: clocks n c.next

/-- the clock after `f` play frames -/
def clock : Nat → Clock
  | 0 => clock0
  | f + 1 => (clock f).next
/-- on this play frame (counted from 0) and later, a Jumpman on the ground dies -/
def timeUp : Nat := 1105
/-- the clock is followed up to this play frame; no jump or fall that is still going on when the time is up lasts so long -/
def lastFrame : Nat := 1230

def timerCell (a : Nat) : Bool := Nat.beq a 0x62B1 || (Nat.beq a 0x62B4 || (Nat.beq a 0x6386 || (Nat.beq a 0x6387 || Nat.beq a 0x62B3)))
/-- the timer cells show the clock of play frame `f` -/
def Tm (f : Nat) (r : Ram) : Prop := r 0x62B1 = (clock f).bonus ∧ r 0x62B4 = (clock f).count ∧ r 0x6386 = (clock f).stage ∧ r 0x6387 = (clock f).grace ∧ r 0x62B3 = 212
/-- the cells of Jumpman, hammer and rivets -/
def moveCell (a : Nat) : Bool := owned a && !(timerCell a || phCell a)

def rivV : V := ⟨1, 8, 0, some (.v 0x6290)⟩
def airV : V := ⟨1, 255, 0, some (.v 0x6216)⟩
/-- 0: nothing is known about 6216 (in a jump or fall); 1: it is 0; 2: it is not 0 -/
def airSto : Nat → Sto | 0 => [] | 1 => [(0x6216, .k 0)] | _ => [(0x6216, airV)]
def rest : Sto := [(0x6290, rivV), (maskCell, .k 0)]
def clockSto (c : Clock) (m : Nat) : Sto := c.sto ++ (airSto m ++ rest)
def anySto (m : Nat) : Sto := [(0x62B1, .top), (0x62B4, .top), (0x6386, .top), (0x6387, .top), (0x62B3, .k 212)] ++ (airSto m ++ rest)
/-- the cut at 30A7 splits the write pointer of the message queue -/
def dX (stop : Nat) : Drive := { stop := stop, cuts := .node .nil 0x30A7 (.l, List.range' 0xC1 63) .nil, masked := true }
def lifeV : V := ⟨1, 255, 0, some (.v 0x6200)⟩
/-- 19C5: before the last test of the life flag -/
def midA (sto : Sto) : AS := { aX with pc := 0x19C5, sto := sto }
def leaveA (sto : Sto) : AS := { aF with sto := sto }
def mask0 : Sto := [(maskCell, .k 0)]

/-- one play frame of the clock, by running the code: the run ends dead or, unless `m = 1`, at 19C5 with the next clock -/
def xOk (R T k : Nat) (c : Clock) (m : Nat) : Bool :=
  match go R T (dX (1 <<< 0x19C5)) k { aX with sto := clockSto c m } with
  | some t => Tr.all (fun W => !Nat.beq m 1 && (W.sub T (midA (clockSto c.next m)) && W.sub T (midA (anySto m)))) k t
  | none => false
/-- the cases to run at play frame `f` -/
def xFrame (R T k f : Nat) (c : Clock) : Bool := bif Nat.blt f timeUp then xOk R T k c 0 else xOk R T k c 1 && xOk R T k c 2
/-- `n` play frames from `f` on -/
def xRun (R T k : Nat) : Nat → Nat → Clock → Bool
  | 0, _, _ => true
  | n + 1, f, c => xFrame R T k f c && xRun R T k n (f + 1) c.next
theorem xRun_ok {R T k n f i} (h : xRun R T k n f (clock f) = true) (h1 : f ≤ i) (h2 : i < f + n) : xFrame R T k i (clock i) = true := by
  induction n generalizing f with
  | zero => omega
  | succ n ih =>
    simp only [xRun, Bool.and_eq_true] at h
    by_cases he : i = f
    · subst he; exact h.1
    · exact ih (f := f + 1) h.2 (by omega) (by omega)

theorem xRun_append {R T k n m f} (h1 : xRun R T k n f (clock f) = true) (h2 : xRun R T k m (f + n) (clock (f + n)) = true) : xRun R T k (n + m) f (clock f) = true := by
  induction n generalizing f with
  | zero => rw [Nat.zero_add]; exact h2
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [xRun, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih (f := f + 1) h1.2 (by rw [show f + 1 + n = f + (n + 1) by omega]; exact h2)⟩

/-- The checks for piece X. -/
structure XGood (p : Parts) (R k : Nat) : Prop where
  frames : ∀ f, f < lastFrame → xFrame R p.tX k f (clock f) = true
  mid : ([0, 2].all fun m => linkA p.tX (midA (anySto m)) (midA mask0) && linkT p.tX p.tX (anySto m) mask0) = true
  dead : (match go R p.tX (dX 0) k (midA ((0x6200, .k 0) :: mask0)) with | some t => Tr.all (fun _ => false) k t | none => false) = true
  alive : (match go R p.tX (dX (1 <<< 0xD2)) k (midA ((0x6200, lifeV) :: mask0)) with
    | some t => Tr.all (fun W => W.sub p.tX (leaveA ((0x6200, lifeV) :: mask0))) k t | none => false) = true
  link : (linkA p.tX (leaveA ((0x6200, lifeV) :: mask0)) aF && linkT p.tX p.F.T ((0x6200, lifeV) :: mask0) aF.sto) = true
  cells : allP (fun a => !both a || keptC (cls p.tX a)) = true

theorem den_const {ρ : Nat → Nat} {n x : Nat} (h : (V.k n).den ρ x) : x = n := Nat.le_antisymm h.2.1 h.1

section
variable {p : Parts} {R k : Nat}

/-- the cells that X leaves alone -/
theorem x_keeps (g : XGood p R k) {ρ b s} {A : AS} (hs : Sat R p.tX ρ b A s) {a : Nat} (ha : both a = true) (hl : look A.sto a = none) : s.m.ram a = ρ a := by
  have h1 := both_page a ha
  have h2 := allP_ok g.cells h1
  simp only [ha, Bool.not_true, Bool.false_or] at h2
  exact hs.v a (page_ram h1) h2 hl

/-- The end of piece X: Jumpman is alive, or the play mode ends. -/
theorem x_tail (g : XGood p R k) {s0 s : S} {n : Nat} {P : Ram → Prop} (hs : At R p.tX s0 P (midA mask0) s)
    (hk : ∀ j, j ≤ n → ∀ s', At R p.F.T s0 (fun r => r 0x6200 ≠ 0 ∧ ∀ a, both a = true → r a = s.m.ram a) aF s' → Ok j s') : Ok n s := by
  have h255 : s.m.ram 0x6200 < 256 := by obtain ⟨_, _, h, _, _⟩ := hs; exact (h.cells 0x6200 (by decide)).2
  have hρ : ∀ ρ, Sat R p.tX ρ s0.sp (midA mask0) s → ρ 0x6200 = s.m.ram 0x6200 := fun ρ h => (x_keeps g h (a := 0x6200) (by decide) (by decide)).symm
  by_cases hz : s.m.ram 0x6200 = 0
  · obtain ⟨ρ, hE, hs1, _, _⟩ := hs.add (h := [(0x6200, .k 0)]) (by decide) (by
      intro ρ _ _ q hq
      rw [List.mem_singleton.1 hq]; simp only [hz]; exact V.den_k _ _)
    have h := g.dead
    split at h
    case h_2 => cases h
    rename_i t ht
    refine (run_ok hE (q := fun _ => True) (intOk_masked rfl _ n) k (Nat.le_refl n) hs1 (fun _ _ => trivial)).2 ht ?_
    intro A' s' j _ hhit _
    have := Tr.all_ok hhit.mem h
    cases this
  · obtain ⟨ρ, hE, hs1, hF, _⟩ := hs.add (h := [(0x6200, lifeV)]) (by decide) (by
      intro ρ _ h q hq
      rw [List.mem_singleton.1 hq]
      refine ⟨Nat.pos_of_ne_zero hz, Nat.le_of_lt_succ h255, by simp [lifeV], fun e he => ?_⟩
      simp only [lifeV, Option.some.injEq] at he
      subst he; exact hρ ρ h)
    have h := g.alive
    split at h
    case h_2 => cases h
    rename_i t ht
    refine (run_ok hE (q := fun _ => True) (intOk_masked rfl _ n) k (Nat.le_refl n) hs1 (fun _ _ => trivial)).2 ht ?_
    intro W s' j hj hhit hW
    have hsub := Tr.all_ok hhit.mem h
    have hW := AS.sub_ok hsub hW
    have hl := g.link
    rw [Bool.and_eq_true] at hl
    obtain ⟨e1, e2⟩ := link_ok (T' := p.F.T) (A := leaveA ((0x6200, lifeV) :: mask0)) (A' := aF) hl.2 hl.1 hW
    have c1 : lifeV.den ρ (s'.m.ram 0x6200) := (hW.cells 0x6200 (by decide)).1
    have c2 : lifeV.den ρ (s.m.ram 0x6200) := (hs1.cells 0x6200 (by decide)).1
    refine hk j (by omega) s' ⟨_, e1, e2, hF.reb hW, ?_, ?_⟩
    · have := c1.1; simp only [lifeV] at this; omega
    · intro a ha
      by_cases h6 : a = 0x6200
      · subst h6; rw [← c1.2.2.2 _ rfl, ← c2.2.2.2 _ rfl]
      · have hn : look ((0x6200, lifeV) :: mask0) a = none := by
          have hma : Nat.beq a maskCell = false := by
            refine beq_f fun h => ?_
            have := both_page a ha; unfold page at this; unfold maskCell at h; omega
          simp only [mask0, look, beq_f h6, hma, cond]
        rw [x_keeps g hW ha hn, x_keeps g hs1 ha hn]

theorem look_app (l l' : Sto) (a : Nat) : look (l ++ l') a = match look l a with | some v => some v | none => look l' a := by
  induction l with
  | nil => rfl
  | cons p l ih => obtain ⟨b, v⟩ := p; simp only [List.cons_append, look]; cases Nat.beq a b <;> simp only [cond, ih]

theorem look_clock {m : Nat} (hm : m ∈ [0, 1, 2]) (c : Clock) : look (clockSto c m) 0x62B1 = some (.k c.bonus) ∧ look (clockSto c m) 0x62B4 = some (.k c.count) ∧
    look (clockSto c m) 0x6386 = some (.k c.stage) ∧ look (clockSto c m) 0x6387 = some (.k c.grace) ∧ look (clockSto c m) 0x62B3 = some (.k 212) ∧ look (clockSto c m) 0x6290 = some rivV ∧
    (m = 0 → look (clockSto c m) 0x6216 = none) ∧ (m = 2 → look (clockSto c m) 0x6216 = some airV) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl <;> refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩ <;> intro h <;> first | rfl | cases h
theorem look_other {m : Nat} (hm : m ∈ [0, 1, 2]) (c : Clock) {a : Nat} (hb : both a = true) (htc : timerCell a = false) (h1 : a ≠ 0x6290) (h2 : a ≠ 0x6216) :
    look (clockSto c m) a = none := by
  simp only [timerCell, Bool.or_eq_false_iff] at htc
  have hma : Nat.beq a maskCell = false := by
    refine beq_f fun h => ?_
    have := both_page a hb; unfold page at this; unfold maskCell at h; omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl <;>
    simp only [clockSto, Clock.sto, airSto, rest, List.cons_append, List.nil_append, look, htc, beq_f h1, beq_f h2, hma, cond]
theorem clockSto_eq (c : Clock) (m : Nat) : (c.sto ++ (airSto m ++ [(0x6290, rivV)])) ++ aX.sto = clockSto c m := by
  have : aX.sto = [(maskCell, .k 0)] := rfl
  rw [this]; unfold clockSto rest
  simp only [List.append_assoc, List.cons_append, List.nil_append]
theorem clockSto_stk {m : Nat} (hm : m ∈ [0, 1, 2]) (c : Clock) : ((c.sto ++ (airSto m ++ [(0x6290, rivV)])).all fun p => !inStk p.1) = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl <;> rfl

theorem Tm.of {f r r'} (h : ∀ a, timerCell a = true → r a = r' a) (ht : Tm f r) : Tm f r' := by
  obtain ⟨t1, t2, t3, t4, t5⟩ := ht
  exact ⟨by rw [← h _ (by decide)]; exact t1, by rw [← h _ (by decide)]; exact t2, by rw [← h _ (by decide)]; exact t3, by rw [← h _ (by decide)]; exact t4, by rw [← h _ (by decide)]; exact t5⟩
theorem timer_owned {a} (h : timerCell a = true) : owned a = true ∧ a ≠ 0x6200 := by
  simp only [timerCell, Bool.or_eq_true] at h
  rcases h with h | h | h | h | h <;> rw [Nat.eq_of_beq_eq_true h] <;> decide
theorem timer_both {a} (h : timerCell a = true) : both a = true := by
  simp only [both, (timer_owned h).1, Bool.true_or]

theorem clock_succ (f : Nat) : clock (f + 1) = (clock f).next := rfl
seal clock Clock.next xOk go tree
/-- One case of piece X. -/
theorem x_case (g : XGood p R k) {f m : Nat} (hm : m ∈ [0, 1, 2]) (hx : xOk R p.tX k (clock f) m = true) (hf : f < timeUp ∨ m ≠ 0) {s0 s : S} {n : Nat}
    {P : Ram → Prop} (hs : At R p.tX s0 P aX s) (ht : Tm f s.m.ram) (h1 : 1 ≤ s.m.ram 0x6290) (h8 : s.m.ram 0x6290 ≤ 8)
    (ha : ∀ ρ : Nat → Nat, ρ 0x6216 = s.m.ram 0x6216 → ∀ q ∈ airSto m, q.2.den ρ (s.m.ram q.1))
    (hk : ∀ j, j ≤ n → ∀ s', At R p.F.T s0 (fun r => r 0x6200 ≠ 0 ∧ Tm (f + 1) r ∧ (f < timeUp ∨ r 0x6216 ≠ 0) ∧ ∀ a, both a = true → timerCell a = false → r a = s.m.ram a) aF s' → Ok j s') :
    Ok n s := by
  obtain ⟨t1, t2, t3, t4, t5⟩ := ht
  have hs1 := hs.add (h := (clock f).sto ++ (airSto m ++ [(0x6290, rivV)])) (clockSto_stk hm _) (by
    intro ρ _ hs q hq
    have hr : ∀ a, both a = true → look aX.sto a = none → s.m.ram a = ρ a := fun a ha hl => x_keeps g hs ha hl
    rcases List.mem_append.1 hq with hq | hq
    · simp only [Clock.sto, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · simp only [t1]; exact V.den_k _ _
      · simp only [t2]; exact V.den_k _ _
      · simp only [t3]; exact V.den_k _ _
      · simp only [t4]; exact V.den_k _ _
      · simp only [t5]; exact V.den_k _ _
    · rcases List.mem_append.1 hq with hq | hq
      · exact ha ρ (hr 0x6216 (by decide) (by decide)).symm q hq
      · rw [List.mem_singleton.1 hq]
        refine ⟨h1, h8, by simp [rivV], fun e he => ?_⟩
        simp only [rivV, Option.some.injEq] at he
        subst he
        exact (hr 0x6290 (by decide) (by decide)).symm)
  rw [clockSto_eq] at hs1
  obtain ⟨ρ, hE, hs1, hF, _⟩ := hs1
  obtain ⟨ρ', _, hs0, _, _⟩ := hs
  -- values at the start, in terms of ρ
  have hr : ∀ a, both a = true → timerCell a = false → a ≠ 0x6290 → a ≠ 0x6216 → s.m.ram a = ρ a := by
    intro a hb htc h1 h2
    exact x_keeps g hs1 hb (look_other hm _ hb htc h1 h2)
  have cell : ∀ {A : AS} {s' : S}, Sat R p.tX ρ s0.sp A s' → ∀ {a v}, isCell a = true → look A.sto a = some v → v.den ρ (s'.m.ram a) := by
    intro A s' h a v hc hl
    have := (h.cells a hc).1
    simp only [cellV, hl] at this; exact this
  have lk := look_clock hm
  unfold xOk at hx
  split at hx
  case h_2 => cases hx
  rename_i t hgo
  refine (run_ok hE (q := fun _ => True) (intOk_masked rfl _ n) k (Nat.le_refl n) hs1 (fun _ _ => trivial)).2 hgo ?_
  intro W s' j hj hhit hW
  have hl := Tr.all_ok hhit.mem hx
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hl
  obtain ⟨hm1, hl1, hl2⟩ := hl
  have hm1 : m ≠ 1 := Nat.ne_of_beq_eq_false hm1
  have hW1 := AS.sub_ok hl1 hW
  have hW2 := AS.sub_ok hl2 hW
  obtain ⟨l1, l2, l3, l4, lr, l5, l6, l7⟩ := lk (clock f).next
  obtain ⟨_, _, _, _, _, l5', _, l7'⟩ := lk (clock f)
  have hm02 : m ∈ [0, 2] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; omega
  have hlink := List.all_eq_true.1 g.mid m hm02
  rw [Bool.and_eq_true] at hlink
  obtain ⟨e1, e2⟩ := link_ok (T' := p.tX) (A := midA (anySto m)) (A' := midA mask0) hlink.2 hlink.1 hW2
  suffices hq : Tm (f + 1) s'.m.ram ∧ (f < timeUp ∨ s'.m.ram 0x6216 ≠ 0) ∧ ∀ a, both a = true → timerCell a = false → s'.m.ram a = s.m.ram a by
    refine x_tail g (P := fun _ => True) ⟨_, e1, e2, hF.reb hW2, trivial⟩ fun i hi s'' hs'' => hk i (by omega) s'' (hs''.imp fun r hr => ⟨hr.1, ?_, ?_, ?_⟩)
    · exact hq.1.of fun a ha => (hr.2 a (timer_both ha)).symm
    · rw [hr.2 0x6216 (by decide)]; exact hq.2.1
    · intro a ha htc; rw [hr.2 a ha]; exact hq.2.2 a ha htc
  refine ⟨?_, ?_, ?_⟩
  · unfold Tm
    rw [clock_succ]
    exact ⟨den_const (cell hW1 (by decide) l1), den_const (cell hW1 (by decide) l2), den_const (cell hW1 (by decide) l3), den_const (cell hW1 (by decide) l4), den_const (cell hW1 (by decide) lr)⟩
  · rcases hf with hf | hf
    · exact .inl hf
    · have hm2 : m = 2 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega
      have := (cell hW1 (by decide) (l7 hm2)).1
      simp only [airV] at this
      exact .inr (by omega)
  · intro a hb htc
    by_cases h6 : a = 0x6290
    · subst h6
      have e3 := (cell hW1 (by decide) l5).2.2.2 _ rfl
      have e4 := (cell hs1 (by decide) l5').2.2.2 _ rfl
      rw [← e3, ← e4]
    by_cases h7 : a = 0x6216
    · subst h7
      by_cases hm2 : m = 2
      · have e3 := (cell hW1 (by decide) (l7 hm2)).2.2.2 _ rfl
        have e4 := (cell hs1 (by decide) (l7' hm2)).2.2.2 _ rfl
        rw [← e3, ← e4]
      · have hm0 : m = 0 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega
        rw [x_keeps g hW1 hb (l6 hm0), x_keeps g hs1 hb ((lk (clock f)).2.2.2.2.2.2.1 hm0)]
    · have hn : look (midA (clockSto (clock f).next m)).sto a = none := look_other hm _ hb htc h6 h7
      rw [x_keeps g hW1 hb hn, hr a hb htc h6 h7]

/-- Piece X on play frame `f`: the clock moves on by one, nothing else changes, and Jumpman survives only if there is time left or he is in the air. -/
theorem x_frame (g : XGood p R k) {f : Nat} (hf : f < lastFrame) {s0 s : S} {n : Nat} {P : Ram → Prop} (hs : At R p.tX s0 P aX s)
    (ht : Tm f s.m.ram) (h1 : 1 ≤ s.m.ram 0x6290) (h8 : s.m.ram 0x6290 ≤ 8)
    (hk : ∀ j, j ≤ n → ∀ s', At R p.F.T s0 (fun r => r 0x6200 ≠ 0 ∧ Tm (f + 1) r ∧ (f < timeUp ∨ r 0x6216 ≠ 0) ∧ ∀ a, both a = true → timerCell a = false → r a = s.m.ram a) aF s' → Ok j s') :
    Ok n s := by
  have h := g.frames f hf
  unfold xFrame at h
  have h255 : s.m.ram 0x6216 < 256 := by obtain ⟨_, _, h, _, _⟩ := hs; exact (h.cells 0x6216 (by decide)).2
  cases hb : Nat.blt f timeUp
  · rw [hb] at h
    simp only [cond, Bool.and_eq_true] at h
    by_cases hz : s.m.ram 0x6216 = 0
    · refine x_case g (m := 1) (by decide) h.1 (.inr (by decide)) hs ht h1 h8 ?_ hk
      intro ρ _ q hq
      rw [List.mem_singleton.1 hq]; simp only [hz]; exact V.den_k _ _
    · refine x_case g (m := 2) (by decide) h.2 (.inr (by decide)) hs ht h1 h8 ?_ hk
      intro ρ hρ q hq
      rw [List.mem_singleton.1 hq]
      refine ⟨Nat.pos_of_ne_zero hz, Nat.le_of_lt_succ h255, by simp [airV], fun e he => ?_⟩
      simp only [airV, Option.some.injEq] at he
      subst he; exact hρ
  · rw [hb] at h
    exact x_case g (m := 0) (by decide) h (.inl (blt_iff.1 hb)) hs ht h1 h8 (fun _ _ q hq => by cases hq) hk
end

/-! ### The theorem with the timer proved -/
/-! HYPOTHESES on the movement code.  `M i f` is a property of the cells of Jumpman, the hammers and the rivets (flags, count, picture) at play
frame `f`, at the place `i` of the handler (0: between interrupts and at 1AC3; 1: at 1C23; 5: after the movement; 6: after the rivets and the edges).
They are stated in parts, so that each can be proved, and checked by running the game, on its own; src/ifcheck.c checks this text on the ROM. -/

/-- the property looks only at the cells of the movement; a dead Jumpman stays allowed; a Jumpman who is alive, does not touch a square and has
time left or is in the air goes on to the next play frame -/
structure MoveFrame (M : Nat → Nat → Ram → Prop) : Prop where
  own : ∀ i f, Of moveCell (M i f)
  dead : ∀ f r r', M 6 f r → (∀ a, moveCell a = true → a ≠ 0x6200 → r a = r' a) → r' 0x6200 = 0 → M 6 f r'
  tick : ∀ f r, M 6 f r → r 0x6200 ≠ 0 → ¬ Touch r → (f < timeUp ∨ r 0x6216 ≠ 0) → M 0 (f + 1) r
/-- DISTANCE BOUND: as long as the game goes on, a rivet is left; and nobody is still in the air at play frame `lastFrame` -/
structure DistanceBound (M : Nat → Nat → Ram → Prop) : Prop where
  rivets : ∀ f r, M 6 f r → 1 ≤ r 0x6290 ∧ r 0x6290 ≤ 8
  late : ∀ f r, M 6 f r → f < lastFrame
/-- HAMMER: a hammer in hand is never so high that it could reach a hazard square -/
def HammerLow (M : Nat → Nat → Ram → Prop) : Prop := ∀ f r, M 6 f r → HamOk r
/-- what a piece of code may assume and must show, on play frame `f` -/
def Mv (M : Nat → Nat → Ram → Prop) (i : Nat) (v : Nat × Nat) (f : Nat) (m : Ram) : Prop := M i f m ∧ Tm f m ∧ Ph v m ∧ NoHit m
/-- MOVEMENT CODE: pieces J and J1 (1AC3 to 1983: walking, climbing, jumping, taking a hammer) -/
structure MoveCode (p : Parts) (R : Nat) (M : Nat → Nat → Ram → Prop) : Prop where
  J : ∀ v f s0 s n, At R p.tJ s0 (Mv M 0 v f) aJ s → Safe R s0 n [(p.E1.T, Mv M 5 v f, aE1), (p.K3.T, Mv M 5 v f, aK3), (p.K1.T, Mv M 1 v f, aK1)] → Ok n s
  J1 : ∀ v f s0 s n, At R p.tJ1 s0 (Mv M 1 v f) aJ1 s → Safe R s0 n [(p.E1.T, Mv M 5 v f, aE1), (p.K3.T, Mv M 5 v f, aK3)] → Ok n s
/-- RIVET CODE: piece R (1998 to 19A7: the hammer in hand, taking a rivet, walking off an edge) -/
def RivetCode (p : Parts) (R : Nat) (M : Nat → Nat → Ram → Prop) : Prop :=
  ∀ v f s0 s n, At R p.tR s0 (Mv M 5 v f) aR s → Safe R s0 n [(p.E2.T, Mv M 6 v f, aE2)] → Ok n s
/-- All of them together.  NOT PROVED (2026-12-24). -/
structure Movement (p : Parts) (R : Nat) (M : Nat → Nat → Ram → Prop) : Prop where
  frame : MoveFrame M
  bound : DistanceBound M
  hammer : HammerLow M
  move : MoveCode p R M
  rivet : RivetCode p R M

/-- the property of the owned cells at place `i` -/
def Inv (M : Nat → Nat → Ram → Prop) (i : Nat) (r : Ram) : Prop := ∃ f, (M (bif Nat.beq i 7 then 6 else i) f r ∧ (i = 7 → r 0x6200 = 0 ∨ ¬ Touch r)) ∧ Tm f r

theorem moveCell_owned {a} (h : moveCell a = true) : owned a = true ∧ timerCell a = false := by
  simp only [moveCell, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at h
  exact ⟨h.1, h.2.1⟩
theorem Safe.weak {R s0 n} {K K' : Cont} (h : Safe R s0 n K) (hk : ∀ r ∈ K', ∃ r' ∈ K, r'.1 = r.1 ∧ r'.2.2 = r.2.2 ∧ ∀ m, r.2.1 m → r'.2.1 m) : Safe R s0 n K' := by
  intro r hr j hj s hs
  obtain ⟨r', h1, h2, h3, h4⟩ := hk r hr
  refine h r' h1 j hj s ?_
  rw [h2, h3]; exact hs.imp h4

theorem touch_of {r r' : Ram} (h : ∀ a, moveCell a = true → a ≠ 0x6200 → r a = r' a) : Touch r → Touch r' := by
  rintro ⟨c, hc, h1⟩
  refine ⟨c, hc, fun q hq => ?_⟩
  have hk : ∀ c ∈ squareCases, ∀ q ∈ c, moveCell q.1 = true ∧ q.1 ≠ 0x6200 := by decide +kernel
  have h2 := hk c hc q hq
  rw [← h _ h2.1 h2.2]; exact h1 q hq

/-- The pieces, from the movement hypotheses and the checked timer. -/
theorem Movement.exact {p : Parts} {R k : Nat} {M : Nat → Nat → Ram → Prop} (g : XGood p R k) (mv : Movement p R M) (v : Nat × Nat) : Exact p R (fun i r => Inv M i r ∧ Ph v r) := by
  -- a piece that starts with `Inv` starts on some play frame
  have split : ∀ {i T : Nat} {s0 : S} {A : AS} {s : S} {n : Nat}, i ≠ 7 → At R T s0 (fun m => (Inv M i m ∧ Ph v m) ∧ NoHit m) A s →
      (∀ f, At R T s0 (Mv M i v f) A s → Ok n s) → Ok n s := by
    intro i T s0 A s n hi ⟨ρ, h1, h2, h3, ⟨⟨f, h4, h5⟩, h7⟩, h6⟩ h
    rw [beq_f hi] at h4
    exact h f ⟨ρ, h1, h2, h3, h4.1, h5, h7, h6⟩
  have back : ∀ {i f : Nat} {m : Ram}, i ≠ 7 → Mv M i v f m → (Inv M i m ∧ Ph v m) ∧ NoHit m := by
    intro i f m hi ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨f, ⟨by rw [beq_f hi]; exact h1, fun h => absurd h hi⟩, h2⟩, h3⟩, h4⟩
  refine { own := ?_, dead := ?_, ham := ?_, J := ?_, J1 := ?_, Rv := ?_, X := ?_ }
  · intro i r r' h ⟨⟨f, ⟨h1, h0⟩, h2⟩, h3, h4⟩
    have hm : ∀ a, moveCell a = true → r a = r' a := fun a ha => h a (moveCell_owned ha).1
    refine ⟨⟨f, ⟨mv.frame.own _ f _ _ hm h1, fun hi => ?_⟩, h2.of fun a ha => h a (timer_owned ha).1⟩, by rw [← h _ (by decide)]; exact h3, by rw [← h _ (by decide)]; exact h4⟩
    rcases h0 hi with h5 | h5
    · exact .inl (by rw [← h _ (by decide)]; exact h5)
    · exact .inr fun ht => h5 (touch_of (fun a ha _ => (hm a ha).symm) ht)
  · intro m m' ⟨⟨f, ⟨h1, _⟩, h2⟩, h3, h4⟩ h h62
    have ho : ∀ a, owned a = true → a ≠ 0x6200 → m a = m' a := fun a ha h' => h a (by unfold ownedE; rw [ha, beq_f h']; rfl)
    have hm : ∀ a, moveCell a = true → a ≠ 0x6200 → m a = m' a := fun a ha h' => ho a (moveCell_owned ha).1 h'
    have h1 : M 6 f m := h1
    refine ⟨⟨f, ⟨?_, fun _ => ?_⟩, h2.of fun a ha => ho a (timer_owned ha).1 (timer_owned ha).2⟩, by rw [← ho _ (by decide) (by decide)]; exact h3, by rw [← ho _ (by decide) (by decide)]; exact h4⟩
    · show M 6 f m'
      rcases h62 with h62 | ⟨_, h62⟩
      · exact mv.frame.dead f m m' h1 hm h62
      · refine mv.frame.own 6 f _ _ (fun a ha => ?_) h1
        by_cases h' : a = 0x6200
        · rw [h', h62]
        · exact hm a ha h'
    · rcases h62 with h62 | ⟨h62, _⟩
      · exact .inl h62
      · exact .inr fun ht => h62 (touch_of (fun a ha h' => (hm a ha h').symm) ht)
  · intro m ⟨⟨f, ⟨h1, _⟩, _⟩, _⟩
    exact mv.hammer f m h1
  · intro s0 s n hs hK
    refine split (i := 0) (by decide) hs fun f hs => mv.move.J v f s0 s n hs (hK.weak ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl)
    · exact ⟨_, .inl rfl, rfl, rfl, fun m h => back (by decide) h⟩
    · exact ⟨_, .inr (.inl rfl), rfl, rfl, fun m h => back (by decide) h⟩
    · exact ⟨_, .inr (.inr rfl), rfl, rfl, fun m h => back (by decide) h⟩
  · intro s0 s n hs hK
    refine split (i := 1) (by decide) hs fun f hs => mv.move.J1 v f s0 s n hs (hK.weak ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl)
    · exact ⟨_, .inl rfl, rfl, rfl, fun m h => back (by decide) h⟩
    · exact ⟨_, .inr rfl, rfl, rfl, fun m h => back (by decide) h⟩
  · intro s0 s n hs hK
    refine split (i := 5) (by decide) hs fun f hs => mv.rivet v f s0 s n hs (hK.weak ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r rfl
    exact ⟨_, rfl, rfl, rfl, fun m h => back (by decide) h⟩
  · intro s0 s n hs hK
    obtain ⟨ρ, h1, h2, h3, ⟨⟨f, ⟨h4, h0⟩, h5⟩, v1, v2⟩, h6⟩ := hs
    have h4 : M 6 f s.m.ram := h4
    have h0 := h0 rfl
    have hr := mv.bound.rivets f _ h4
    refine x_frame g (mv.bound.late f _ h4) (P := fun _ => True) ⟨ρ, h1, h2, h3, trivial⟩ h5 hr.1 hr.2 fun j hj s' hs' => ?_
    refine hK _ (List.mem_singleton.2 rfl) j hj s' (hs'.imp fun r hr => ?_)
    obtain ⟨g0, g1, g2, g3⟩ := hr
    have g4 : ∀ a, moveCell a = true → r a = s.m.ram a := fun a ha => g3 a (by simp only [both, (moveCell_owned ha).1, Bool.true_or]) (moveCell_owned ha).2
    refine ⟨⟨⟨f + 1, ⟨mv.frame.tick f r ?_ g0 ?_ g2, fun h => by cases h⟩, g1⟩, by rw [g3 _ (by decide) (by decide)]; exact v1, by rw [g3 _ (by decide) (by decide)]; exact v2⟩, ?_⟩
    · exact mv.frame.own 6 f _ _ (fun a ha => (g4 a ha).symm) h4
    · intro ht
      rcases h0 with h0 | h0
      · exact g0 (by rw [g4 _ (by decide)]; exact h0)
      · exact h0 (touch_of (fun a ha _ => g4 a ha) ht)
    · refine hitAny_of _ _ (fun a ha => ?_) h6
      refine (g3 a (by simp only [both, ha, Bool.or_true]) ?_).symm
      cases ht : timerCell a
      · rfl
      · simp only [hitCell, Bool.or_eq_true, within_iff] at ha
        simp only [timerCell, Bool.or_eq_true] at ht
        have ha' : a = 0x6345 ∨ (0x6350 ≤ a ∧ a < 0x6355) := by
          rcases ha with ha | ha
          · exact .inl (Nat.eq_of_beq_eq_true ha)
          · exact .inr ha
        rcases ht with h | h | h | h | h <;> have := Nat.eq_of_beq_eq_true h <;> omega

theorem Movement.ownInv {p : Parts} {R : Nat} {M : Nat → Nat → Ram → Prop} (mv : Movement p R M) : Of ownedM (Inv M 0) := by
  intro r r' h ⟨f, ⟨h1, _⟩, h2⟩
  refine ⟨f, ⟨mv.frame.own _ f _ _ (fun a ha => h a ?_) h1, fun h => by cases h⟩, h2.of fun a ha => h a ?_⟩
  · simp only [moveCell, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at ha
    simp only [ownedM, ha.1, ha.2.2, Bool.not_false, Bool.and_true]
  · simp only [timerCell, Bool.or_eq_true] at ha
    rcases ha with h | h | h | h | h <;> rw [Nat.eq_of_beq_eq_true h] <;> decide
end DK
