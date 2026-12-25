/-
  The two lowest bits of the divider never matter.

  The model moves the divider by 4 clocks per M-cycle, and nothing looks at bits
  0 and 1.  So a console whose divider is d + 1, d + 2 or d + 3, with d a
  multiple of 4, does exactly what the console with divider d does.
-/
import GBLean.Transfer
namespace GB
namespace Sys

theorem al_iff (x : UInt16) : x &&& 3 = 0 ↔ x.toNat % 4 = 0 := by
  have h3 : x.toNat &&& 3 = x.toNat % 4 := Nat.and_two_pow_sub_one_eq_mod x.toNat 2
  rw [← UInt16.toNat_inj, UInt16.toNat_and, ← h3]; rfl

theorem add_low {d r : UInt16} (h : d &&& 3 = 0) (hr : r < 4) : (d + r).toNat = d.toNat + r.toNat := by
  have h1 := (al_iff d).mp h
  have h2 : r.toNat < 4 := UInt16.lt_iff_toNat_lt.mp hr
  have h3 := d.toNat_lt
  rw [UInt16.toNat_add]; omega

theorem mask_low {d r m : UInt16} (h : d &&& 3 = 0) (hr : r < 4) (hm : m &&& 3 = 0) : (d + r) &&& m = d &&& m := by
  apply UInt16.toNat_inj.mp
  rw [UInt16.toNat_and, UInt16.toNat_and, add_low h hr]
  have h1 := (al_iff d).mp h
  have h2 : r.toNat < 4 := UInt16.lt_iff_toNat_lt.mp hr
  have h4 := (al_iff m).mp hm
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and]
  by_cases hi : i < 2
  · have : m.toNat.testBit i = false := by
      rw [show m.toNat = 2 ^ 2 * (m.toNat / 4) by omega, Nat.testBit_two_pow_mul]; simp; omega
    simp [this]
  · congr 1
    have e1 : (d.toNat + r.toNat) / 2 ^ 2 = d.toNat / 2 ^ 2 := by omega
    have e2 : ∀ x : Nat, x.testBit i = (x / 2 ^ 2).testBit (i - 2) := by
      intro x; rw [Nat.testBit_div_two_pow]; congr 1; omega
    rw [e2, e2, e1]

theorem timBit_low {d r : UInt16} (h : d &&& 3 = 0) (hr : r < 4) (t : UInt8) : timBit t (d + r) = timBit t d := by
  unfold timBit
  rw [mask_low h hr]
  repeat' split
  all_goals decide

theorem al_add4 {d : UInt16} (h : d &&& 3 = 0) : (d + 4) &&& 3 = 0 := by
  have := (al_iff d).mp h
  rw [al_iff, UInt16.toNat_add]
  show (d.toNat + 4) % 65536 % 4 = 0
  omega

macro "dv" : tactic => `(tactic| ((repeat' split) <;> rfl))

/-! ### Which operations leave the divider alone -/
section
variable (s : Sys)
theorem raise_dv (c a) : (s.raise c a).div = s.div := by unfold raise; split <;> rfl
theorem needDef_dv (a) : (s.needDef a).div = s.div := by unfold needDef; split; exact raise_dv ..; rfl
theorem define_dv (a) : (s.define a).div = s.div := by unfold define; dsimp only; dv
theorem setJoy_dv (p j) : (s.setJoy p j).div = s.div := by unfold setJoy; dsimp only; split <;> rfl
theorem statUpd_dv (en) : (s.statUpd en).div = s.div := by
  unfold statUpd
  split
  · rfl
  · dsimp only
    have h1 : ∀ t : Sys, ∀ c : Bool, (if c = true then t.irq 2 else t).div = t.div := by intro t c; cases c <;> rfl
    rw [h1]
    split
    · exact raise_dv ..
    · rfl
theorem ppuEvent_dv : s.ppuEvent.div = s.div := by
  unfold ppuEvent
  split
  · rfl
  · split
    · split
      · rw [startMode3_cases]
      · rfl
    · split <;> rfl
theorem tE_dv : s.tE.div = s.div := by
  unfold tE
  split
  · have h1 : ∀ t : Sys, t.tC.div = t.div := by intro t; unfold tC; split; exact ppuEvent_dv ..; rfl
    have h2 : ∀ t : Sys, t.tD.div = t.div := by intro t; unfold tD; split; exact statUpd_dv ..; rfl
    exact (h2 _).trans (h1 _)
  · rfl
theorem dA_dv : s.dA.div = s.div := by unfold dA; dv
theorem dmaTick_dv : s.dmaTick.div = s.div := by
  rw [dmaTick_eq]
  split
  · exact dA_dv s
  · split
    · exact dA_dv s
    · show (dE (dD s.dA.dAdr (dC (dB s.dA.dAdr s.dA)))).div = _
      have b : ∀ t a, (dB a t).div = t.div := by intro t a; unfold dB; split; exact raise_dv ..; rfl
      have c : ∀ t, (dC t).div = t.div := by intro t; unfold dC; split <;> rfl
      have d : ∀ t a, (dD a t).div = t.div := by intro t a; unfold dD; split; exact needDef_dv ..; rfl
      unfold dE
      rw [define_dv, d, c, b, dA_dv]
theorem tF_dv : s.tF.div = s.div := by unfold tF; split; exact dmaTick_dv s; rfl
theorem timInc_dv : s.timInc.div = s.div := by unfold timInc; split <;> rfl

/-! ### The timer and the serial clock -/

def tT (o : UInt16) (s : Sys) : Sys := if s.tac &&& 4 != 0 || s.timSt != 0 then s.timerTick o else s
def tS (o : UInt16) (s : Sys) : Sys := if s.serN != 0 then s.serialTick o else s
theorem tick_stages : s.tick = tF (tE (tS s.div (tT s.div (tA s)))) := rfl

def tPre (s : Sys) : Sys :=
  if s.timSt == 1 then { s with tima := s.tma, timSt := 2, ifl := s.ifl ||| 4 }
  else if s.timSt == 2 then { s with timSt := 0 } else s
theorem timerTick_eq (o) : s.timerTick o = if timBit s.tPre.tac o && !timBit s.tPre.tac s.tPre.div then s.tPre.timInc else s.tPre := rfl
theorem tPre_dv : s.tPre.div = s.div := by unfold tPre; dv
theorem timerTick_dv (o) : (s.timerTick o).div = s.div := by
  rw [timerTick_eq]; split
  · exact (timInc_dv _).trans (tPre_dv s)
  · exact tPre_dv s
theorem serialTick_dv (o) : (s.serialTick o).div = s.div := by unfold serialTick; dsimp only; dv
theorem tick_dv : s.tick.div = s.div + 4 := by
  rw [tick_stages, tF_dv, tE_dv]
  have h1 : ∀ t o, (tS o t).div = t.div := by intro t o; unfold tS; split; exact serialTick_dv ..; rfl
  have h2 : ∀ t o, (tT o t).div = t.div := by intro t o; unfold tT; split; exact timerTick_dv ..; rfl
  rw [h1, h2]; rfl

variable {r : UInt16} (hr : r < 4)
include hr
omit hr in
theorem timInc_low : (s.addDiv r).timInc = s.timInc.addDiv r := by unfold timInc; comm
omit hr in
theorem tPre_low : (s.addDiv r).tPre = s.tPre.addDiv r := by unfold tPre; comm
theorem timerTick_low {o : UInt16} (h : s.div &&& 3 = 0) (ho : o &&& 3 = 0) : (s.addDiv r).timerTick (o + r) = (s.timerTick o).addDiv r := by
  rw [timerTick_eq, timerTick_eq, tPre_low s]
  have h' : s.tPre.div &&& 3 = 0 := by rw [tPre_dv]; exact h
  generalize s.tPre = t at h' ⊢
  simp only [show (t.addDiv r).tac = t.tac from rfl, show (t.addDiv r).div = t.div + r from rfl, timBit_low h' hr, timBit_low ho hr]
  exact comm_ite (fun _ => timInc_low t) fun _ => rfl
theorem serialTick_low {o : UInt16} (h : s.div &&& 3 = 0) (ho : o &&& 3 = 0) : (s.addDiv r).serialTick (o + r) = (s.serialTick o).addDiv r := by
  unfold serialTick
  simp only [show (s.addDiv r).div = s.div + r from rfl, mask_low h hr (m := 0x100) (by decide), mask_low ho hr (m := 0x100) (by decide)]
  comm
theorem tick_low (h : s.div &&& 3 = 0) : (s.addDiv r).tick = s.tick.addDiv r := by
  rw [tick_stages, tick_stages]
  have e0 : (s.addDiv r).tA = s.tA.addDiv r := by simp only [tA, addDiv, UInt16.add_assoc, UInt16.add_comm 4 r]
  have ha : s.tA.div &&& 3 = 0 := al_add4 h
  have e1 : tT (s.addDiv r).div (s.tA.addDiv r) = (tT s.div s.tA).addDiv r :=
    comm_ite (fun _ => timerTick_low _ hr ha h) fun _ => rfl
  have hb : (tT s.div s.tA).div &&& 3 = 0 := by unfold tT; split; rw [timerTick_dv]; exact ha; exact ha
  have e2 : tS (s.addDiv r).div ((tT s.div s.tA).addDiv r) = (tS s.div (tT s.div s.tA)).addDiv r :=
    comm_ite (fun _ => serialTick_low _ hr hb h) fun _ => rfl
  rw [e0, e1, e2, tE_div, tF_div]
end

/-- `b` is `a` with a divider that is ahead by less than an M-cycle -/
def Low (a b : Sys) : Prop := a.div &&& 3 = 0 ∧ ∃ r, r < 4 ∧ b = a.addDiv r

theorem addDiv_zero (s : Sys) : s.addDiv 0 = s := by
  unfold addDiv; rw [UInt16.add_zero]

theorem low_op {a b : Sys} (f : Sys → Sys) (hd : ∀ δ s, f (s.addDiv δ) = (f s).addDiv δ) (hv : ∀ s, (f s).div = s.div)
    (h : Low a b) : Low (f a) (f b) := by
  obtain ⟨h1, r, hr, rfl⟩ := h
  exact ⟨by rw [hv]; exact h1, r, hr, hd _ _⟩

theorem readFx_dv (s : Sys) (a) : (s.readFx a).div = s.div := by
  obtain ⟨f, hf⟩ := Tr.readFx_fault s a; rw [hf]
theorem ack_dv (s : Sys) (m) : (s.ack m).div = s.div := by
  unfold ack; dsimp only; split
  · exact raise_dv ..
  · rfl
theorem idu_dv (s : Sys) (a) : (s.idu a).div = s.div := by unfold idu; split; exact raise_dv ..; rfl
theorem latch_dv (s : Sys) (b) : (s.latch b).div = s.div := by
  unfold latch; dsimp only; rw [setJoy_dv]
  split
  · rw [raise_dv]; split <;> rfl
  · split <;> rfl

theorem peek_low {a b : Sys} (h : Low a b) (adr) : b.peek adr = a.peek adr := by
  obtain ⟨h1, r, hr, rfl⟩ := h
  by_cases ha : adr = 0xFF04
  · subst ha
    have e : ∀ s : Sys, s.peek 0xFF04 = (s.div >>> 8).toUInt8 := by
      intro s
      unfold peek
      simp only [show decide ((0xFF04 : UInt16) < 0xFF00) = false by decide, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
      rfl
    rw [e, e]
    congr 1
    apply UInt16.toNat_inj.mp
    rw [UInt16.toNat_shiftRight, UInt16.toNat_shiftRight]
    show (a.div + r).toNat >>> 8 = a.div.toNat >>> 8
    rw [add_low h1 hr, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have := (al_iff a.div).mp h1
    have h2 : r.toNat < 4 := UInt16.lt_iff_toNat_lt.mp hr
    omega
  · exact peek_div _ _ _ ha

theorem dv_ite {c : Prop} [Decidable c] {x y : Sys} {d : UInt16} (h1 : c → x.div = d) (h2 : ¬c → y.div = d) :
    (if c then x else y).div = d := by
  by_cases h : c
  · rw [ite_eq_left h]; exact h1 h
  · rw [ite_eq_right h]; exact h2 h

theorem ioWrite_dv (s : Sys) (r v) (h : r ≠ 4) : (s.ioWrite r v).div = s.div := by
  unfold ioWrite
  refine dv_ite (fun _ => setJoy_dv ..) fun _ => dv_ite (fun _ => rfl) fun _ => ?_
  refine dv_ite (fun _ => dv_ite (fun _ => raise_dv { s with sc := v &&& 0x81, serN := 8 } _ _) fun _ => rfl) fun _ => ?_
  refine dv_ite (fun h' => absurd (by simpa using h') h) fun _ => ?_
  refine dv_ite (fun _ => dv_ite (fun _ => rfl) fun _ => rfl) fun _ => dv_ite (fun _ => dv_ite (fun _ => rfl) fun _ => rfl) fun _ => ?_
  refine dv_ite (fun _ => dv_ite (fun _ => timInc_dv { s with tac := v &&& 7 }) fun _ => rfl) fun _ => dv_ite (fun _ => rfl) fun _ => ?_
  refine dv_ite (fun _ => dv_ite (fun _ => dv_ite (fun _ => ?_) fun _ => rfl) fun _ => dv_ite (fun _ => ?_) fun _ => ?_) fun _ => ?_
  · exact dv_ite (x := s.raise fLcdOff 0xFF40) (y := s) (fun _ => raise_dv ..) fun _ => rfl
  · exact dv_ite (x := { s with m3u := true }) (y := s) (fun _ => rfl) fun _ => rfl
  · exact statUpd_dv { s with lcdc := v, line := 0, cyc := 1, first := true, lyEq := false } _
  refine dv_ite (fun _ => (statUpd_dv { s.statUpd 0x78 with stat := v &&& 0x78 } _).trans (statUpd_dv s _)) fun _ => ?_
  refine dv_ite (fun _ => rfl) fun _ => dv_ite (fun _ => ?_) fun _ => dv_ite (fun _ => statUpd_dv { s with lyc := v } _) fun _ => ?_
  · exact dv_ite (x := { s with m3u := true }) (y := s) (fun _ => rfl) fun _ => rfl
  repeat' (first | rfl | (refine dv_ite (fun _ => ?_) fun _ => ?_))

theorem poke_dv (s : Sys) (a v) (h : a ≠ 0xFF04) : (s.poke a v).div = s.div := by
  unfold poke
  split
  · split
    · rfl
    · exact raise_dv ..
  split
  · split
    · rfl
    · exact define_dv ..
  split
  · rename_i h1; exact ioWrite_dv _ _ _ fun h3 => h (ff04 h1 h3)
  split
  · have e : (if s.oamScan = true then s.raise fOamBug a else if s.m3vague = true then s.raise fMode3 a else s).div = s.div := by
      split
      · exact raise_dv ..
      · split
        · exact raise_dv ..
        · rfl
    dsimp only
    generalize (if s.oamScan = true then s.raise fOamBug a else if s.m3vague = true then s.raise fMode3 a else s) = t at e ⊢
    split
    · exact (define_dv _ _).trans e
    · exact e
  split
  · exact define_dv ..
  split
  · rfl
  split
  · have e : (if s.m3vague = true then s.raise fMode3 a else s).div = s.div := by
      split
      · exact raise_dv ..
      · rfl
    dsimp only
    generalize (if s.m3vague = true then s.raise fMode3 a else s) = t at e ⊢
    split
    · exact e
    · exact e
  · rfl

theorem divReset_low {s : Sys} {r : UInt16} (h : s.div &&& 3 = 0) (hr : r < 4) :
    (s.addDiv r).divReset = s.divReset ∧ s.divReset.div = 0 := by
  have hz : (if timBit s.tac s.div = true then ({ s with div := 0 } : Sys).timInc else { s with div := 0 }).div = 0 := by
    split
    · exact timInc_dv { s with div := 0 }
    · rfl
  constructor
  · unfold divReset
    dsimp only
    rw [show timBit (s.addDiv r).tac (s.addDiv r).div = timBit s.tac s.div from timBit_low h hr s.tac]
    show (if (if timBit s.tac s.div = true then ({ s with div := 0 } : Sys).timInc else { s with div := 0 }).serN != 0 then
        (if timBit s.tac s.div = true then ({ s with div := 0 } : Sys).timInc else { s with div := 0 }).serialTick (s.div + r)
      else (if timBit s.tac s.div = true then ({ s with div := 0 } : Sys).timInc else { s with div := 0 })) = _
    generalize (if timBit s.tac s.div = true then ({ s with div := 0 } : Sys).timInc else { s with div := 0 }) = t
    have e : t.serialTick (s.div + r) = t.serialTick s.div := by
      unfold serialTick
      rw [mask_low h hr (by decide)]
    rw [e]
  · unfold divReset
    dsimp only
    exact dv_ite (fun _ => (serialTick_dv _ _).trans hz) fun _ => hz

theorem poke_low {a b : Sys} (h : Low a b) (adr v) : Low (a.poke adr v) (b.poke adr v) := by
  obtain ⟨h1, r, hr, rfl⟩ := h
  by_cases ha : adr = 0xFF04
  · subst ha
    have e : ∀ s : Sys, s.poke 0xFF04 v = s.divReset := by
      intro s
      unfold poke
      simp only [show decide ((0xFF04 : UInt16) < 0xFF00) = false by decide, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
      rfl
    rw [e, e, (divReset_low h1 hr).1]
    exact ⟨by rw [(divReset_low h1 hr).2]; decide, 0, by decide, (addDiv_zero _).symm⟩
  · exact ⟨by rw [poke_dv _ _ _ ha]; exact h1, r, hr, poke_div _ _ _ _ ha (Or.inr fun t => timBit_low h1 hr t)⟩

theorem lowSim : Sim Low (fun _ => True) where
  tickS _ _ := trivial
  tick a b h _ := by
    obtain ⟨h1, r, hr, rfl⟩ := h
    exact ⟨by show a.tick.div &&& 3 = 0; rw [tick_dv]; exact al_add4 h1, r, hr, tick_low a hr h1⟩
  readS _ _ _ := trivial
  read a b adr h _ := low_op (fun s => s.readFx adr) (fun _ _ => readFx_div ..) (fun _ => readFx_dv ..) h
  peek a b adr h _ := peek_low (low_op (fun s => s.readFx adr) (fun _ _ => readFx_div ..) (fun _ => readFx_dv ..) h) adr
  pokeS _ _ _ _ := trivial
  poke a b adr v h _ := poke_low h adr v
  iduS _ _ _ := trivial
  idu a b w h _ := low_op (fun s => s.idu w) (fun _ _ => idu_div ..) (fun _ => idu_dv ..) h
  ackS _ _ _ := trivial
  ack a b x h _ := low_op (fun s => s.ack x) (fun _ _ => ack_div ..) (fun _ => ack_dv ..) h
  illS _ _ _ := trivial
  ill a b o h _ := low_op (fun s => s.raise fIllegal o.toUInt16) (fun _ _ => raise_div ..) (fun _ => raise_dv ..) h
  ie a b h _ := by obtain ⟨_, r, _, rfl⟩ := h; rfl
  iflag a b h _ := by
    obtain ⟨h1, r, hr, rfl⟩ := h
    show (a.addDiv r).iflag = a.iflag
    rw [iflag_eq, iflag_eq, tick_low a hr h1]; rfl
  hflag a b h _ := by
    obtain ⟨h1, r, hr, rfl⟩ := h
    show (a.addDiv r).hflag = a.hflag
    unfold hflag
    rw [tick_low a hr h1]; rfl

end Sys
end GB
