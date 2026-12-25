import Mach.Sym

/-! # Soundness of the symbolic executor

Adapted from the Dragster project next door (`Dragster/Machine/SymSound.lean`). -/

namespace Mach.Sym
open Mos Atari

variable {rom : Nat} {io : Io} {ρ : Nat → Nat}

theorem litOf_eq {v : V} {n x : Nat} (h : litOf v = some n) (hr : Rel rom ρ v x) : x = n := by
  unfold litOf at h
  split at h
  · cases h; exact (hr _ rfl).symm
  · cases h

theorem select_ram {addr c : Nat} (h : select addr = .ram c) : c < 128 := by
  have key : ∀ (b1 b2 b3 : Bool), (bif b1 then Chip.rom (addr % 4096) else bif b2 then .chips else bif b3 then .chips else .ram (addr % 128)) =
      .ram c → c < 128 := by
    intro b1 b2 b3 h
    cases b1 <;> cases b2 <;> cases b3 <;> simp only [Bool.cond_true, Bool.cond_false, reduceCtorEq, Chip.ram.injEq] at h
    omega
  exact key _ _ _ h

theorem chip_rel (hk : Known ρ io) (addr : Nat) : Rel rom ρ (chipCell addr) (io addr % 256) := by
  unfold chipCell
  cases h1 : Nat.beq addr 0x280 with
  | true => rw [Nat.eq_of_beq_eq_true h1, hk.sticks]; intro e h; cases h; rfl
  | false =>
    cases h2 : Nat.beq addr 0x282 with
    | true => rw [Nat.eq_of_beq_eq_true h2, hk.switches]; intro e h; cases h; rfl
    | false => exact Rel.none _

theorem srd_rel (hk : Known ρ io) {cs : Cells} {ram : Nat → Nat} (h : ∀ i, i < 128 → Rel rom ρ (getCell cs i) (ram i)) (addr : Nat) :
    Rel rom ρ (srd rom cs addr) (rd (⟨rom, ram, io⟩ : Mem) addr) := by
  unfold srd
  show Rel rom ρ _ (match select addr with
    | .rom o => romByte rom o
    | .ram c => ram c
    | .chips => io addr % 256)
  cases hs : select addr with
  | rom o => exact Rel.lit _
  | ram c => exact h c (select_ram hs)
  | chips => exact chip_rel hk _

theorem prog_eq {ram : Nat → Nat} {addr b : Nat} (h : prog rom addr = some b) :
    rd (⟨rom, ram, io⟩ : Mem) addr = b := by
  unfold prog at h
  show (match select addr with
    | .rom o => romByte rom o
    | .ram c => ram c
    | .chips => io addr % 256) = b
  split at h
  · rename_i o ho; rw [ho]; exact Option.some.inj h
  · cases h

theorem wr_rom (ram : Nat → Nat) (addr v : Nat) :
    wr (⟨rom, ram, io⟩ : Mem) addr v = ⟨rom, (wr (⟨rom, ram, io⟩ : Mem) addr v).ram, io⟩ := by
  show (match select addr with
    | .ram c => (⟨rom, update ram c v, io⟩ : Mem)
    | _ => ⟨rom, ram, io⟩) = _
  cases h : select addr <;> simp [wr, h]

theorem swr_rel {cs : Cells} {ram : Nat → Nat} (h : ∀ i, i < 128 → Rel rom ρ (getCell cs i) (ram i)) (addr : Nat)
    {v : V} {b : Nat} (hv : Rel rom ρ v b) :
    ∀ i, i < 128 → Rel rom ρ (getCell (swr cs addr v) i) ((wr (⟨rom, ram, io⟩ : Mem) addr b).ram i) := by
  intro i hi
  unfold swr
  show Rel rom ρ _ ((match select addr with
    | .ram c => (⟨rom, update ram c b, io⟩ : Mem)
    | _ => ⟨rom, ram, io⟩).ram i)
  cases select addr with
  | rom o => exact h i hi
  | chips => exact h i hi
  | ram c =>
    simp only [getCell_setCell, update]
    cases Nat.beq i c with
    | true => exact hv
    | false => exact h i hi

theorem Regs.withPc {σ : SState} {r : Cpu} (h : Regs rom ρ σ r) {p : Nat} (q : Nat) {cs : Cells}
    {fs : Facts} : Regs rom ρ { σ with pc := p, cells := cs, facts := fs } { r with pc := q } := ⟨h.a, h.x, h.y, h.sp, h.c, h.z, h.d, h.n, h.v⟩

theorem sAddr_eq {σ : SState} {s : State} (h : SRel rom ρ σ s) {md : Md} {ea : Nat}
    (he : sAddr rom σ md = some ea) : operandAddr s.cpu (⟨rom, s.ram, io⟩ : Mem) md = ea := by
  have hp := h.pc
  cases md <;> simp only [sAddr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, reduceCtorEq] at he <;> simp only [operandAddr, rd2, hp]
  · exact he
  · exact he
  · exact he
  · exact prog_eq he
  · obtain ⟨b, hb, x, hx, rfl⟩ := he
    rw [prog_eq hb, litOf_eq hx h.regs.x]
  · obtain ⟨b, hb, x, hx, rfl⟩ := he
    rw [prog_eq hb, litOf_eq hx h.regs.y]
  · obtain ⟨b, hb, rfl⟩ := he
    rw [prog_eq hb]
  · obtain ⟨b, hb, b', hb', rfl⟩ := he
    rw [prog_eq hb, prog_eq hb']
  · obtain ⟨b, hb, b', hb', x, hx, rfl⟩ := he
    rw [prog_eq hb, prog_eq hb', litOf_eq hx h.regs.x]
  · obtain ⟨b, hb, b', hb', x, hx, rfl⟩ := he
    rw [prog_eq hb, prog_eq hb', litOf_eq hx h.regs.y]

/-- Closes goals of the form "this symbolic value describes that number". -/
macro "rel" : tactic => `(tactic| (repeat first
  | assumption
  | exact Rel.lit _
  | exact Rel.none _
  | exact Regs.a ‹_› | exact Regs.x ‹_› | exact Regs.y ‹_› | exact Regs.sp ‹_›
  | exact Regs.c ‹_› | exact Regs.z ‹_› | exact Regs.d ‹_› | exact Regs.n ‹_› | exact Regs.v ‹_›
  | refine mkU_rel ‹_› _ ?_
  | refine mkB_rel ‹_› _ ?_ ?_
  | refine mkT_rel ‹_› _ ?_ ?_ ?_))

theorem toNat_false {b : Bool} (h : b.toNat = 0) : b = false := by cases b <;> simp_all
theorem toNat_true {b : Bool} (h : b.toNat = 1) : b = true := by cases b <;> simp_all

theorem sRead_sound {σ τ : SState} {r : Cpu} (h : Regs rom ρ σ r) (hf : σ.facts.Hold rom ρ) {b : V} {v : Nat}
    (hb : Rel rom ρ b v) {mn : Mn} (he : sRead σ b mn = some τ) :
    ∃ t, execRead r v mn = some t ∧ Regs rom ρ τ t ∧ τ.cells = σ.cells ∧ τ.facts = σ.facts := by
  cases mn <;> simp only [sRead, reduceCtorEq] at he
  case ADC =>
    split at he
    · rename_i hd
      have hd := toNat_false (litOf_eq hd h.d)
      cases he
      refine ⟨_, by simp only [execRead, hd, Bool.cond_false]; rfl, ?_, rfl, rfl⟩
      constructor <;> (try simp only [SState.nz, Cpu.nz]) <;> rel
      all_goals (rw [← hd]; exact h.d)
    · rename_i hd
      have hd := toNat_true (litOf_eq hd h.d)
      cases he
      refine ⟨_, by simp only [execRead, hd, Bool.cond_true]; rfl, ?_, rfl, rfl⟩
      constructor <;> (try dsimp only) <;> rel
      all_goals (rw [← hd]; exact h.d)
    · cases he
  case SBC =>
    split at he
    · rename_i hd
      have hd := toNat_false (litOf_eq hd h.d)
      cases he
      refine ⟨_, by simp only [execRead, hd, Bool.cond_false]; rfl, ?_, rfl, rfl⟩
      constructor <;> (try simp only [SState.nz, Cpu.nz]) <;> rel
      all_goals (rw [← hd]; exact h.d)
    · rename_i hd
      have hd := toNat_true (litOf_eq hd h.d)
      cases he
      refine ⟨_, by simp only [execRead, hd, Bool.cond_true]; rfl, ?_, rfl, rfl⟩
      constructor <;> (try simp only [SState.nz, Cpu.nz]) <;> rel
      all_goals (rw [← hd]; exact h.d)
    · cases he
  all_goals
    cases he
    refine ⟨_, rfl, ?_, rfl, rfl⟩
    constructor <;> (try simp only [SState.nz, Cpu.nz]) <;> rel

theorem sStore_sound {σ : SState} {r : Cpu} (h : Regs rom ρ σ r) {b : V} {mn : Mn}
    (he : sStore σ mn = some b) : ∃ v, execStore r mn = some v ∧ Rel rom ρ b v := by
  cases mn <;> simp only [sStore, reduceCtorEq] at he <;> cases he <;> exact ⟨_, rfl, by rel⟩

theorem sRmw_sound {fs : Facts} (hf : fs.Hold rom ρ) {c b : V} {k : Bool} {v : Nat} (hc : Rel rom ρ c k.toNat)
    (hb : Rel rom ρ b v) {mn : Mn} {r : V × V} (he : sRmw fs c b mn = some r) :
    ∃ w, execRmw k v mn = some w ∧ Rel rom ρ r.1 w.1 ∧ Rel rom ρ r.2 w.2.toNat := by
  cases mn <;> simp only [sRmw, reduceCtorEq] at he <;> cases he <;> refine ⟨_, rfl, ?_, ?_⟩ <;> rel

theorem sImplied_sound {σ τ : SState} {r : Cpu} (h : Regs rom ρ σ r) (hf : σ.facts.Hold rom ρ) {mn : Mn}
    (he : sImplied σ mn = some τ) :
    ∃ t, execImplied r mn = some t ∧ Regs rom ρ τ t ∧ τ.cells = σ.cells ∧ τ.facts = σ.facts := by
  cases mn <;> simp only [sImplied, reduceCtorEq] at he <;> cases he <;>
    refine ⟨_, rfl, ?_, rfl, rfl⟩ <;> constructor <;> (try simp only [SState.nz, Cpu.nz]) <;> rel

theorem sBranch_sound {σ : SState} {r : Cpu} (h : Regs rom ρ σ r) {mn : Mn} {f : V} {t : Nat}
    (he : sBranch σ mn = some (f, t)) :
    ∃ b : Bool, t < 2 ∧ Rel rom ρ f b.toNat ∧ branchTaken r mn = some (Nat.beq b.toNat t) := by
  cases mn <;> simp only [sBranch, reduceCtorEq] at he <;> cases he
  · exact ⟨r.c, by omega, h.c, by simp only [branchTaken]; cases r.c <;> rfl⟩
  · exact ⟨r.c, by omega, h.c, by simp only [branchTaken]; cases r.c <;> rfl⟩
  · exact ⟨r.z, by omega, h.z, by simp only [branchTaken]; cases r.z <;> rfl⟩
  · exact ⟨r.n, by omega, h.n, by simp only [branchTaken]; cases r.n <;> rfl⟩
  · exact ⟨r.z, by omega, h.z, by simp only [branchTaken]; cases r.z <;> rfl⟩
  · exact ⟨r.n, by omega, h.n, by simp only [branchTaken]; cases r.n <;> rfl⟩
  · exact ⟨r.v, by omega, h.v, by simp only [branchTaken]; cases r.v <;> rfl⟩
  · exact ⟨r.v, by omega, h.v, by simp only [branchTaken]; cases r.v <;> rfl⟩

theorem sOther_sound (hk : Known ρ io) {σ τ : SState} {s : State} (h : SRel rom ρ σ s) {mn : Mn} {ea : Nat}
    (he : sOther rom σ ea mn = some τ) :
    ∃ t, execOther s.cpu (⟨rom, s.ram, io⟩ : Mem) ea mn = some t ∧ SRel rom ρ τ ⟨t.1, t.2.ram⟩ := by
  have hp := h.pc
  have hr := h.regs
  cases mn <;> simp only [sOther, reduceCtorEq] at he
  case JMP =>
    cases he
    exact ⟨_, rfl, hr.withPc _, rfl, h.ram, h.facts⟩
  case JSR =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at he
    obtain ⟨sp, hsp, lo, hlo, hi, hhi, rfl⟩ := he
    have hsp := litOf_eq hsp hr.sp
    have hw := swr_rel (rom := rom) (io := io) h.ram (stk sp)
      (Rel.lit (ρ := ρ) ((σ.pc + 2) % 65536 / 256))
    have hw2 := swr_rel (rom := rom) (io := io) hw (stk (dec sp))
      (Rel.lit (ρ := ρ) ((σ.pc + 2) % 65536 % 256))
    refine ⟨_, rfl, ⟨hr.a, hr.x, hr.y, ?_, hr.c, hr.z, hr.d, hr.n, hr.v⟩, ?_, ?_, h.facts⟩
    · rw [hsp]; exact Rel.lit _
    · simp only [hp, hsp]
      rw [prog_eq hlo, wr_rom s.ram, wr_rom, prog_eq hhi]
    · simp only [hp, hsp]
      rw [wr_rom s.ram]
      exact hw2
  case RTS =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at he
    obtain ⟨sp, hsp, lo, hlo, hi, hhi, rfl⟩ := he
    have hsp := litOf_eq hsp hr.sp
    refine ⟨_, rfl, ⟨hr.a, hr.x, hr.y, ?_, hr.c, hr.z, hr.d, hr.n, hr.v⟩, ?_, h.ram, h.facts⟩
    · rw [hsp]; exact Rel.lit _
    · simp only [rd2, hsp]
      rw [litOf_eq hlo (srd_rel (io := io) hk h.ram _), litOf_eq hhi (srd_rel (io := io) hk h.ram _)]

theorem tab_read {ram : Nat → Nat} {base i : Nat} (h : inRom base = true) (hi : i < 256) :
    rd (⟨rom, ram, io⟩ : Mem) ((base + i) % 65536) = romByte rom ((base + i) % 4096) := by
  simp only [inRom, Bool.and_eq_true] at h
  have h1 := Nat.eq_of_beq_eq_true h.1.1
  have h2 := Nat.le_of_ble_eq_true h.1.2
  have h3 := Nat.le_of_ble_eq_true h.2
  have e : (base + i) % 65536 = base + i := Nat.mod_eq_of_lt (by omega)
  have hs : select ((base + i) % 65536) = .rom ((base + i) % 4096) := by
    unfold select
    have : (base + i) / 4096 % 2 = 1 := by omega
    rw [e, this]; rfl
  show (match select ((base + i) % 65536) with
    | .rom o => romByte rom o
    | .ram c => ram c
    | .chips => io ((base + i) % 65536) % 256) = _
  rw [hs]

theorem sTab_rel (hk : Known ρ io) {σ : SState} {s : State} (h : SRel rom ρ σ s) (hb : s.Bytes) (md : Md) :
    Rel rom ρ (sTab rom σ md) (rd (⟨rom, s.ram, io⟩ : Mem) (operandAddr s.cpu (⟨rom, s.ram, io⟩ : Mem) md)) := by
  have hp := h.pc
  unfold sTab
  split
  · split
    · rename_i l hh e hl hh' he
      cases hr : inRom (l + 256 * hh) with
      | false => exact Rel.none _
      | true =>
        simp only [Bool.cond_true, operandAddr, rd2, hp, prog_eq hl, prog_eq hh']
        rw [tab_read hr hb.x]
        intro e' h'; cases h'
        rw [E.ev, h.regs.x _ he]
    · exact Rel.none _
  · split
    · rename_i l hh e hl hh' he
      cases hr : inRom (l + 256 * hh) with
      | false => exact Rel.none _
      | true =>
        simp only [Bool.cond_true, operandAddr, rd2, hp, prog_eq hl, prog_eq hh']
        rw [tab_read hr hb.y]
        intro e' h'; cases h'
        rw [E.ev, h.regs.y _ he]
    · exact Rel.none _
  · split
    · rename_i p hpr
      split
      · rename_i l hh e hl hh' he
        cases hr : inRom (l + 256 * hh) with
        | false => exact Rel.none _
        | true =>
          simp only [Bool.cond_true, operandAddr, rd2, hp, prog_eq hpr]
          rw [litOf_eq hl (srd_rel (io := io) hk h.ram _), litOf_eq hh' (srd_rel (io := io) hk h.ram _), tab_read hr hb.y]
          intro e' h'; cases h'
          rw [E.ev, h.regs.y _ he]
      · exact Rel.none _
    · exact Rel.none _
  · exact Rel.none _

theorem sFire_rel (hk : Known ρ io) {σ τ : SState} {r t : Cpu} {ram : Nat → Nat} {md : Md} {mn : Mn} (hf : σ.facts.Hold rom ρ)
    (hea : ∀ ea, sAddr rom σ md = some ea → operandAddr r (⟨rom, ram, io⟩ : Mem) md = ea)
    (ht : execRead r (rd (⟨rom, ram, io⟩ : Mem) (operandAddr r (⟨rom, ram, io⟩ : Mem) md)) mn = some t) (h : Regs rom ρ τ t) :
    Regs rom ρ (sFire σ (sAddr rom σ md) mn τ) t ∧ (sFire σ (sAddr rom σ md) mn τ).cells = τ.cells ∧
      (sFire σ (sAddr rom σ md) mn τ).facts = τ.facts := by
  unfold sFire
  split
  · rename_i a ha
    cases e : Nat.beq a 0x0C with
    | false => exact ⟨h, rfl, rfl⟩
    | true =>
      refine ⟨⟨h.a, h.x, h.y, h.sp, h.c, h.z, h.d, ?_, h.v⟩, rfl, rfl⟩
      rw [hea a ha, Nat.eq_of_beq_eq_true e] at ht
      cases ht
      show Rel rom ρ _ (Mos.bit7 (io 0x0C % 256)).toNat
      rw [hk.fire]
      have c : Rel rom ρ (some (.cell 258)) (ρ 258) := by intro e h; cases h; rfl
      exact mkU_rel hf .bit7 c
  · exact ⟨h, rfl, rfl⟩

/-- **One symbolic instruction covers the real one**, whatever the chips answer in the registers without a name. -/
theorem symStep_sound {σ : SState} {s : State} {l : List SState} (h : SRel rom ρ σ s) (hb : s.Bytes)
    (he : symStep rom σ = some l) (io : Io) (hkn : Known ρ io) :
    ∃ t, next rom io s = some t ∧ ∃ τ, τ ∈ l ∧ SRel rom ρ τ t := by
  have hp := h.pc
  have hr := h.regs
  have hf := h.facts
  simp only [symStep, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
  obtain ⟨op, hop, ⟨mn, md⟩, hdec, he⟩ := he
  have hstep : next rom io s = (exec s.cpu (⟨rom, s.ram, io⟩ : Mem) mn md).map fun r => ⟨r.1, r.2.ram⟩ := by
    unfold next Mos.step
    rw [hp, prog_eq hop, hdec]
  rw [hstep]
  simp only at he
  unfold exec
  split at he <;> rename_i hk <;> simp only [hk]
  · -- read
    have hrel : Rel rom ρ (match sAddr rom σ md with
        | some ea => srd rom σ.cells ea
        | none => sTab rom σ md)
        (rd (⟨rom, s.ram, io⟩ : Mem) (operandAddr s.cpu (⟨rom, s.ram, io⟩ : Mem) md)) := by
      split
      · rename_i ea hea; rw [sAddr_eq h hea]; exact srd_rel hkn h.ram _
      · exact sTab_rel hkn h hb md
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at he
    obtain ⟨τ, hτ, rfl⟩ := he
    obtain ⟨t, ht, hrt, hc, hfa⟩ := sRead_sound hr hf hrel hτ
    obtain ⟨hrt, hc', hfa'⟩ := sFire_rel hkn hf (fun _ => sAddr_eq h) ht hrt
    rw [ht]
    refine ⟨_, rfl, _, List.mem_singleton.mpr rfl, hrt.withPc _, by simp only [hp], ?_, ?_⟩
    · simp only [hc', hc]; exact h.ram
    · simp only [hfa', hfa]; exact hf
  · -- store
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at he
    obtain ⟨ea, hea, b, hb, rfl⟩ := he
    obtain ⟨v, hv, hrel⟩ := sStore_sound hr hb
    rw [hv, sAddr_eq h hea]
    exact ⟨_, rfl, _, List.mem_singleton.mpr rfl, hr.withPc _, by simp only [hp], swr_rel h.ram _ hrel, hf⟩
  · -- read-modify-write
    split at he
    · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at he
      obtain ⟨r, hrm, rfl⟩ := he
      obtain ⟨w, hw, h1, h2⟩ := sRmw_sound hf hr.c hr.a hrm
      simp only [hw]
      refine ⟨_, rfl, _, List.mem_singleton.mpr rfl, ?_, by simp only [hp], h.ram, hf⟩
      constructor <;> (try simp only [SState.nz, Cpu.nz]) <;> rel
    · rename_i hacc
      simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at he
      obtain ⟨ea, hea, r, hrm, rfl⟩ := he
      obtain ⟨w, hw, h1, h2⟩ := sRmw_sound hf hr.c (srd_rel (rom := rom) (io := io) hkn h.ram ea) hrm
      rw [sAddr_eq h hea]
      split
      · exact absurd rfl hacc
      · rw [hw]
        refine ⟨_, rfl, _, List.mem_singleton.mpr rfl, ?_, by simp only [hp], swr_rel h.ram _ h1, hf⟩
        constructor <;> (try simp only [SState.nz, Cpu.nz]) <;> rel
  · -- registers only
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at he
    obtain ⟨τ, hτ, rfl⟩ := he
    obtain ⟨t, ht, hrt, hc, hfa⟩ := sImplied_sound hr hf hτ
    rw [ht]
    refine ⟨_, rfl, _, List.mem_singleton.mpr rfl, hrt.withPc _, by simp only [hp], ?_, ?_⟩
    · simp only [hc]; exact h.ram
    · simp only [hfa]; exact hf
  · -- branch
    simp only [Option.bind_eq_some_iff] at he
    obtain ⟨ea, hea, ⟨f, t⟩, hb, he⟩ := he
    obtain ⟨b, ht, hrel₀, hbt⟩ := sBranch_sound hr hb
    have hrel : Rel rom ρ (f.map (look σ.facts)) b.toNat := by
      intro e he
      obtain ⟨e₀, h₀, rfl⟩ := Option.map_eq_some_iff.mp he
      rw [look_ev hf]; exact hrel₀ _ h₀
    rw [hbt, sAddr_eq h hea]
    refine ⟨_, rfl, ?_⟩
    simp only at he
    generalize f.map (look σ.facts) = f at he hrel
    split at he
    · cases he
      cases Nat.beq b.toNat t with
      | true => exact ⟨_, List.mem_cons_self .., hr.withPc _, rfl, h.ram, hf⟩
      | false =>
        exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hr.withPc _, by simp only [hp, Bool.cond_false],
          h.ram, hf⟩
    · rename_i n
      cases he
      have := hrel _ rfl
      simp only [E.ev] at this
      refine ⟨_, List.mem_singleton.mpr rfl, hr.withPc _, ?_, h.ram, hf⟩
      simp only [this, hp]
    · rename_i e _
      cases he
      have hev := hrel _ rfl
      cases hbt' : Nat.beq b.toNat t with
      | true =>
        refine ⟨_, List.mem_cons_self .., hr.withPc _, rfl, h.ram, ?_⟩
        intro e' n hm
        rcases List.mem_cons.mp hm with hm | hm
        · cases hm; rw [hev]; exact Nat.eq_of_beq_eq_true hbt'
        · exact hf _ _ hm
      | false =>
        refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hr.withPc _,
          by simp only [hp, Bool.cond_false], h.ram, ?_⟩
        intro e' n hm
        rcases List.mem_cons.mp hm with hm | hm
        · cases hm; rw [hev]
          have hne : b.toNat ≠ t := fun hh => by rw [hh, Nat.beq_refl] at hbt'; cases hbt'
          have : b.toNat < 2 := by cases b <;> decide
          omega
        · exact hf _ _ hm
  · -- jumps and subroutines
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at he
    obtain ⟨ea, hea, τ, hτ, rfl⟩ := he
    have hea' : operandAddr s.cpu (⟨rom, s.ram, io⟩ : Mem) md = ea := by
      split at hea
      · cases hea; rfl
      · exact sAddr_eq h hea
      · cases hea
    obtain ⟨t, ht, hrt⟩ := sOther_sound (io := io) hkn h hτ
    rw [hea', ht]
    exact ⟨_, rfl, _, List.mem_singleton.mpr rfl, hrt⟩

end Mach.Sym
