import DK.Field
/-!
# The calculation of a frame covers the machine

`Rel N r0 r`: what the row `N` says about a memory `r` that was `r0` at the start.  `chain_row`: a successful run through a chain of exact pieces covers
everything the machine can do in it.
-/
namespace DK.Row

theorem force_eq {α : Type} (n : Nat) (f : Nat → α) : force n f = f n := by cases n <;> rfl
def Rel (N : Nat) (r0 r : Nat → Nat) : Prop := ∀ a ∈ cellL, ∀ kv, codeC (val N a) a = some kv → r a = kv.den r0
theorem codeC_val {w a : Nat} (h : 256 ≤ w) : codeC w a = some (.n (w - 256)) := by unfold codeC; rw [Nat.ble_eq_true_of_le h]; rfl
theorem codeC_zero (a : Nat) : codeC 0 a = some (.s a) := rfl
theorem Rel.known {N r0 r a} (h : Rel N r0 r) (ha : a ∈ cellL) (hv : 256 ≤ val N a) : r a + 256 = val N a := by
  have : r a = val N a - 256 := h a ha (.n (val N a - 256)) (codeC_val hv)
  omega
theorem Rel.keep {N r0 r a} (h : Rel N r0 r) (ha : a ∈ cellL) (hv : val N a = 0) : r a = r0 a := h a ha (.s a) (by rw [hv]; exact codeC_zero a)
theorem codeC_some {w a kv} (h : codeC w a = some kv) : (256 ≤ w ∧ kv = .n (w - 256)) ∨ (w = 0 ∧ kv = .s a) := by
  unfold codeC at h
  cases h1 : Nat.ble 256 w
  · rw [h1] at h
    cases h2 : Nat.beq w 0
    · rw [h2] at h; cases h
    · rw [h2] at h; exact .inr ⟨Nat.eq_of_beq_eq_true h2, (Option.some.inj h).symm⟩
  · rw [h1] at h; exact .inl ⟨Nat.le_of_ble_eq_true h1, (Option.some.inj h).symm⟩
theorem codeC_codeOf {a : Nat} {o : Option KV} {kv : KV} (h : codeC (codeOf a o) a = some kv) : o = some kv := by
  unfold codeOf at h
  split at h
  · rename_i v
    cases h1 : Nat.ble v 255
    · rw [h1] at h; cases h
    · rw [h1] at h
      have h2 : codeC (256 + v) a = some kv := h
      rw [codeC_val (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h2; exact h2
  · rename_i b
    cases h1 : Nat.beq b a
    · rw [h1] at h; cases h
    · rw [h1] at h; rw [Nat.eq_of_beq_eq_true h1]; exact h
  · cases h
theorem codeOf_lt (a : Nat) (o : Option KV) : codeOf a o < 65536 := by
  unfold codeOf
  split
  · rename_i v
    cases h1 : Nat.ble v 255
    · exact (by decide : (1 : Nat) < 65536)
    · have := Nat.le_of_ble_eq_true h1; show 256 + v < 65536; omega
  · rename_i b; cases Nat.beq b a <;> decide
  · decide

theorem upd_val {K : Know} {N a : Nat} (ha : a ∈ cellL) : ∀ l : Sto, val (upd K N l) a = match look l a with | some v => codeOf a (v.at K) | none => val N a
  | [] => rfl
  | (b, v) :: l => by
    have ih := upd_val (K := K) (N := N) ha l
    show val (bif Nat.beq (slot b) 511 then upd K N l else setF (upd K N l) (slot b) (codeOf b (v.at K))) a = _
    unfold look
    cases h1 : Nat.beq (slot b) 511
    · unfold val
      show fld (setF _ _ _) _ = _
      rw [fld_set (codeOf_lt _ _)]
      cases h2 : Nat.beq a b
      · rw [if_neg fun h => Nat.ne_of_beq_eq_false h2 (slot_inj h (slot_of ha))]; exact ih
      · rw [Nat.eq_of_beq_eq_true h2, if_pos rfl]; rfl
    · cases h2 : Nat.beq a b
      · exact ih
      · have := Nat.eq_of_beq_eq_true h2
        exact absurd (Nat.eq_of_beq_eq_true h1) (this ▸ slot_of ha)

def cellsOk (T : Nat) : Bool := cellL.all fun a => isRam a && keptC (cls T a)
theorem cell_ram {a : Nat} (h : a ∈ cellL) : 0x6200 ≤ a ∧ a < 0x7800 := by
  have key : (cellL.all fun a => Nat.ble 0x6200 a && Nat.blt a 0x7800) = true := by decide +kernel
  have := List.all_eq_true.1 key a h
  simp only [Bool.and_eq_true] at this
  exact ⟨Nat.le_of_ble_eq_true this.1, blt_iff.1 this.2⟩
theorem know_cell {R T : Nat} {k : Kn} {a : Nat} (h : a ∈ cellL) : know R T k a = codeC (val k.1 a) a := by
  have := cell_ram h
  show (bif Nat.blt a 0x4000 then _ else bif Nat.ble 0x10014 a then _ else bif Nat.beq (slot a) 511 then _ else codeC (fld k.1 (slot a)) a) = _
  rw [blt_f (by omega : 0x4000 ≤ a), beq_f (slot_of h)]
  cases h1 : Nat.ble 0x10014 a
  · rfl
  · have := Nat.le_of_ble_eq_true h1; omega
theorem Rel.upd {R T : Nat} (hT : cellsOk T = true) {k : Kn} {A : AS} {r0 r : Nat → Nat}
    (h : ∀ a ∈ cellL, ∀ kv, nextK T (know R T k) A a = some kv → r a = kv.den r0) : Rel (upd (know R T k) k.1 A.sto) r0 r := by
  intro a ha kv hk
  have h1 := List.all_eq_true.1 hT a ha
  simp only [Bool.and_eq_true] at h1
  refine h a ha kv ?_
  unfold nextK nextC
  rw [h1.1, h1.2]
  rw [upd_val ha] at hk
  cases hl : look A.sto a with
  | some v => rw [hl] at hk; exact codeC_codeOf hk
  | none => rw [hl] at hk; show know R T k a = some kv; rw [know_cell ha]; exact hk

theorem fld_low {n v : Nat} (h : v < 65536) : fld (n * 65536 + v) 0 = v := by rw [fld_eq]; simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]; omega
theorem fld_high {n v i : Nat} (h : v < 65536) : fld (n * 65536 + v) (i + 1) = fld n i := by
  rw [fld_eq, fld_eq, show 2 ^ (16 * (i + 1)) = 65536 * 2 ^ (16 * i) by rw [show 16 * (i + 1) = 16 + 16 * i by omega, Nat.pow_add], ← Nat.div_div_eq_div_mul]
  congr 2; omega
theorem fld_nil (i : Nat) : fld 0 i = 0 := by rw [fld_eq, Nat.zero_div]
theorem regC_lt (K v) : regC K v < 65536 := by
  unfold regC
  split
  · rename_i x _; cases h : Nat.ble x 255
    · exact (by decide : (0 : Nat) < 65536)
    · have := Nat.le_of_ble_eq_true h; show 256 + x < 65536; omega
  · decide
theorem regK_regC {K v kv} (h : regK (regC K v) = some kv) : v.at K = some kv := by
  unfold regC at h
  split at h
  · rename_i x hx
    cases h1 : Nat.ble x 255
    · rw [h1] at h; cases h
    · rw [h1] at h
      have h2 : regK (256 + x) = some kv := h
      unfold regK at h2; rw [Nat.ble_eq_true_of_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h2
      rw [hx]; exact h2
  · cases h
def regV (f : File V) : Nat → Option V
  | 0 => some f.a | 1 => some f.b | 2 => some f.c | 3 => some f.d | 4 => some f.e | 5 => some f.h | 6 => some f.l | 7 => some f.xh | 8 => some f.xl | 9 => some f.yh | 10 => some f.yl | _ => none
theorem regA_regV (K : Know) (f : File V) (i : Nat) : regA K f i = match regV f i with | some v => v.at K | none => none := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> rfl
theorem nextG_reg (B T : Nat) (K : Know) (A : AS) (i : Nat) (hB : 0x4000 ≤ B) : nextG B T K A (B + i) = match regV A.f i with | some v => v.at K | none => none := by
  unfold nextG
  rw [blt_f (Nat.le_trans hB (Nat.le_add_right _ _)), blt_f (Nat.le_add_right B i), Nat.add_sub_cancel_left]
  exact regA_regV K A.f i
theorem nextA_reg (T : Nat) (K : Know) (A : AS) (i : Nat) : nextA T K A (0x10014 + i) = match regV A.f i with | some v => v.at K | none => none :=
  nextG_reg 0x10014 T K A i (by decide)
theorem nextA_low {T : Nat} {K : Know} {A : AS} {a : Nat} (h : Nat.blt a 0x4000 = true) : nextA T K A a = K a := by
  unfold nextA nextG; rw [h]; rfl
theorem nextA_ram {T : Nat} {K : Know} {A : AS} {a : Nat} (h : Nat.blt a 0x4000 = false) (h' : Nat.blt a 0x10014 = true) : nextA T K A a = nextK T K A a := by
  unfold nextA nextG; rw [h, h']; rfl
/-- the registers as fields: number `i` -/
theorem regs_ok {B : Nat} {K : Know} {f : File V} {r0 ρ : Nat → Nat} {i : Nat} {kv : KV} (h : regK (fld (regsOf K f) i) = some kv)
    (hr : ∀ v, regV f i = some v →
      ∀ kv, v.at K = some kv → ρ (B + i) = kv.den r0) : ρ (B + i) = kv.den r0 := by
  unfold regsOf at h
  simp only [List.foldl_cons, List.foldl_nil] at h
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals simp only [fld_high (regC_lt _ _), fld_low (regC_lt _ _), Nat.zero_add] at h
  all_goals first | exact hr _ rfl _ (regK_regC h) | skip
  rw [fld_nil] at h; cases h

theorem bif_some {c : Bool} {x : Nat} {kv : KV} (h : (bif c then some (KV.n x) else none) = some kv) : c = true ∧ kv = .n x := by
  cases c
  · cases h
  · exact ⟨rfl, (Option.some.inj h).symm⟩
theorem den_n {r0 : Nat → Nat} {x y : Nat} {kv : KV} (h : y = x) (hk : kv = .n x) : y = kv.den r0 := by rw [hk]; exact h
theorem tabC_eq (T a : Nat) : tabC T a = bif constC T a then some (KV.n (gl T a % 256)) else none := rfl
theorem tabC_ok {T a : Nat} {ρ : Nat → Nat} (h : Con T ρ) {kv : KV} {r0 : Nat → Nat} (hk : tabC T a = some kv) : ρ a = kv.den r0 :=
  have h1 := bif_some ((tabC_eq T a).symm.trans hk)
  den_n (h a h1.1) h1.2
theorem knowG_cases {B R T : Nat} {k : Kn} {a : Nat} {kv : KV} (h : knowG B R T k a = some kv) :
    (a < 0x4000 ∧ kv = .n (romb R a)) ∨ (B ≤ a ∧ regK (fld k.2 (a - B)) = some kv) ∨ (slot a = 511 ∧ tabC T a = some kv) ∨ slot a ≠ 511 := by
  by_cases ha : slot a = 511
  · unfold knowG at h
    cases h5 : Nat.blt a 0x4000
    · rw [h5] at h
      cases h6 : Nat.ble B a
      · rw [h6] at h
        refine .inr (.inr (.inl ⟨ha, ?_⟩))
        have e : Nat.beq (slot a) 511 = true := by rw [ha]; exact Nat.beq_refl 511
        have h : (bif Nat.beq (slot a) 511 then tabC T a else codeC (fld k.1 (slot a)) a) = some kv := h
        rw [e] at h; exact h
      · rw [h6] at h; exact .inr (.inl ⟨Nat.le_of_ble_eq_true h6, h⟩)
    · rw [h5] at h
      exact .inl ⟨blt_iff.1 h5, (Option.some.inj h).symm⟩
  · exact .inr (.inr (.inr ha))
theorem knowG_ok {B R T : Nat} {k : Kn} {r0 ρ : Nat → Nat} (h1 : ∀ a, a < 0x4000 → ρ a = romb R a) (h2 : Rel k.1 r0 ρ) (h3 : Con T ρ)
    (hB : ∀ a ∈ cellL, knowG B R T k a = codeC (val k.1 a) a)
    (h4 : ∀ i kv, regK (fld k.2 i) = some kv → ρ (B + i) = kv.den r0) : (knowG B R T k).ok r0 ρ := by
  intro a kv h
  rcases knowG_cases h with ⟨ha, rfl⟩ | ⟨ha, hk⟩ | ⟨_, hk⟩ | ha
  · exact h1 a ha
  · have h8 := h4 _ kv hk
    rw [Nat.add_sub_cancel' ha] at h8; exact h8
  · exact tabC_ok h3 hk
  · have hc := slot_mem ha
    exact h2 a hc kv (by rw [← h]; exact (hB a hc).symm)
theorem know_ok {R T : Nat} {k : Kn} {r0 ρ : Nat → Nat} (h1 : ∀ a, a < 0x4000 → ρ a = romb R a) (h2 : Rel k.1 r0 ρ) (h3 : Con T ρ)
    (h4 : ∀ i kv, regK (fld k.2 i) = some kv → ρ (0x10014 + i) = kv.den r0) : (know R T k).ok r0 ρ :=
  knowG_ok h1 h2 h3 (fun _ h => know_cell h) h4

theorem nxt_ok {R T : Nat} (hT : cellsOk T = true) : NxOk (know R T) (nxt R T) T := by
  intro k A f h
  unfold nxt at h
  rw [force_eq, force_eq] at h
  refine ⟨_, h, fun r0 ρ hC hn => know_ok (fun a ha => ?_) (Rel.upd hT fun a ha kv hk => ?_) hC fun i kv hk => ?_⟩
  · have : nextA T (know R T k) A a = some (.n (romb R a)) := by
      rw [nextA_low (blt_iff.2 ha)]
      unfold know knowG; rw [blt_iff.2 ha]; rfl
    exact hn a _ this
  · have h1 := cell_ram ha
    refine hn a kv ?_
    rw [nextA_ram (blt_f (by omega : 0x4000 ≤ a)) (blt_iff.2 (by omega : a < 0x10014))]; exact hk
  · exact regs_ok (B := 0x10014) hk fun v hv kv' hv' => hn _ kv' (by rw [nextA_reg, hv]; exact hv')

/-- the start of a segment fits the start of a piece -/
def startOk (T0 T : Nat) (A A' : AS) : Bool := linkT T0 T [] [] && (linkS T0 T A.sto A'.sto && linkA T0 A A')
/-- `Knows`, for the cells that a row may speak about -/
theorem Knows.rel {N : Nat} {r : Nat → Nat} (h : Knows N r) (hc : clean N = true) : Rel N r r := by
  intro a ha kv hk
  rcases codeC_some hk with ⟨h1, rfl⟩ | ⟨_, rfl⟩
  · rcases List.mem_append.1 ha with h2 | h2
    · have := h a h2 h1; show r a = val N a - 256; omega
    · have := Nat.eq_of_beq_eq_true (List.all_eq_true.1 hc a h2); omega
  · rfl

theorem chain_row {R T0 T : Nat} {L : List Piece} {g : AS → Option Nat} {Es : List (Nat × AS)} (hc : ChainOk R T L g Es) (hT : cellsOk T = true)
    (hC : (L.all fun p => conSto T p.A.sto) = true) (hEs : (Es.all fun e => e.2.sto.all (fun p => p.2.lowE) && (e.2.stk.all V.lowE && allF noE e.2.f)) = true)
    {A0 : AS} {n i : Nat} (hi : i < L.length) (h0 : startOk T0 T A0 (atP L i).A = true) {fin : Kn → AS → Bool} {N : Nat} (hN : clean N = true)
    (hrun : runP (know R T) (nxt R T) T (atP L) g (finD (know R T) Es fin) n i (N, 0) = true) {P : Ram → Prop} {s0 s : S} {m : Nat}
    (hs : At R T0 s0 P A0 s) (hK : Knows N s.m.ram)
    (hfin : ∀ K A e j s', j ≤ m → fin K A = true → g A = none → e ∈ Es → A.pc = e.2.pc → Rel (upd (know R T K) K.1 A.sto) s.m.ram s'.m.ram →
      At R e.1 s0 (fun _ => True) e.2 s' → Ok j s') : Ok m s := by
  obtain ⟨ρ, E0, S0, F0, _⟩ := hs
  simp only [startOk, Bool.and_eq_true] at h0
  obtain ⟨E1, S1⟩ := link_okP (linkS_P h0.1 h0.2.1) h0.2.2 S0
  have hCi := List.all_eq_true.1 hC _ (atP_mem hi)
  refine chain_ok hc hC hEs (nxt_ok hT) hi hrun E1 S1 (F0.reb S0) (r0 := s.m.ram) (know_ok (fun a ha => ?_) (fun a ha kv hk => ?_) ((S1.con hCi).tag _) fun i kv hk => ?_) ?_
  · rw [tagρ_agree _ _ a (by omega)]; exact E1.rom a ha
  · have h1 := cell_ram ha
    have h2 := isRam_iff.1 (Bool.and_eq_true_iff.1 (List.all_eq_true.1 hT a ha)).1
    rw [tagρ_agree _ _ a (by omega), reb_ram (by omega) (by omega)]
    exact hK.rel hN a ha kv hk
  · rw [fld_nil] at hk; cases hk
  · intro K A e j s' hj hf hg he hp hk ha
    exact hfin K A e j s' (Nat.le_of_lt hj) hf hg he hp (Rel.upd hT fun a _ kv h => hk a kv h) ha
end DK.Row
