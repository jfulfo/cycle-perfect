/-
  Other memory contents: which operations do not notice them, and what a write
  does to them.
-/
import GBLean.Shift
namespace GB

/-! ### Byte arrays -/

theorem ba_get (x : ByteArray) (i : Nat) : x.get! i = x.data[i]?.getD 0 := by
  cases x with | mk d => simp [ByteArray.get!, getElem!_def]; cases d[i]? <;> rfl
theorem ba_set_size (x : ByteArray) (i : Nat) (v : UInt8) : (x.set! i v).size = x.size := by
  cases x with | mk d => simp [ByteArray.set!, ByteArray.size]
theorem ba_get_set (x : ByteArray) (i j : Nat) (v : UInt8) :
    (x.set! i v).get! j = if i = j ∧ i < x.size then v else x.get! j := by
  rw [ba_get, ba_get]
  cases x with | mk d =>
  simp only [ByteArray.set!, ByteArray.size, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases h : i = j
  · subst h
    by_cases h2 : i < d.size
    · simp [h2]
    · simp [h2]
  · simp [h]
theorem ba_ext (x y : ByteArray) (h1 : x.size = y.size) (h2 : ∀ i, x.get! i = y.get! i) : x = y := by
  apply ByteArray.ext
  apply Array.ext h1
  intro i hi hj
  have := h2 i
  rw [ba_get, ba_get] at this
  rw [Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hj] at this
  exact this

/-- `x` and `y` agree wherever `un` is 0 -/
def Agree1 (un x y : ByteArray) : Prop := x.size = y.size ∧ ∀ i, un.get! i = 0 → x.get! i = y.get! i

theorem Agree1.set {un x y : ByteArray} (h : Agree1 un x y) (i : Nat) (v : UInt8) :
    Agree1 (un.set! i 0) (x.set! i v) (y.set! i v) := by
  refine ⟨by rw [ba_set_size, ba_set_size]; exact h.1, fun j hj => ?_⟩
  rw [ba_get_set, ba_get_set, h.1]
  by_cases hc : i = j ∧ i < y.size
  · obtain ⟨rfl, hc2⟩ := hc; simp [hc2]
  · simp only [hc, ite_false]
    rw [ba_get_set] at hj
    by_cases hi : i = j ∧ i < un.size
    · obtain ⟨rfl, _⟩ := hi
      have hy : ¬ i < y.size := fun hh => hc ⟨rfl, hh⟩
      have hx : ¬ i < x.size := by rw [h.1]; exact hy
      have e1 : x.data[i]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hx)
      have e2 : y.data[i]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hy)
      rw [ba_get, ba_get, e1, e2]
    · simp only [hi, ite_false] at hj
      exact h.2 j hj

/-- no byte is marked -/
def noneLeft (un : ByteArray) : Bool := un.data.all (· == 0)
theorem noneLeft_get {un : ByteArray} (h : noneLeft un = true) (i : Nat) : un.get! i = 0 := by
  rw [ba_get]
  by_cases hi : i < un.data.size
  · have := Array.all_eq_true.mp h i hi
    rw [Array.getElem?_eq_getElem hi]; simpa using this
  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hi)]; rfl
theorem Agree1.eq {un x y : ByteArray} (h : Agree1 un x y) (hn : noneLeft un = true) : x = y :=
  ba_ext _ _ h.1 fun i => h.2 i (noneLeft_get hn i)

namespace Sys

/-- what a CPU write does to the memories, OAM DMA being off -/
def Mem.wr (m : Mem) (s : Sys) (adr : UInt16) (v : UInt8) : Mem :=
  if adr ≥ 0xFF80 then
    if adr == 0xFFFF then m else { m with hram := m.hram.set! (adr &&& 0x7F).toNat v }
  else if adr ≥ 0xFF00 then m
  else if adr ≥ 0xFE00 then
    if adr < 0xFEA0 && s.oamW then { m with oam := m.oam.set! (adr &&& 0xFF).toNat v } else m
  else if adr ≥ 0xC000 then { m with wram := m.wram.set! (adr &&& 0x1FFF).toNat v }
  else if adr < 0x8000 then m
  else if adr < 0xA000 then
    if s.vramW then { m with vram := m.vram.set! (adr &&& 0x1FFF).toNat v } else m
  else m

/-- the byte of memory behind an address; 0 if there is none -/
def Mem.at (m : Mem) (adr : UInt16) : UInt8 :=
  if adr ≥ 0xFF80 then if adr == 0xFFFF then 0 else m.hram.get! (adr &&& 0x7F).toNat
  else if adr ≥ 0xFF00 then 0
  else if adr ≥ 0xFE00 then if adr < 0xFEA0 then m.oam.get! (adr &&& 0xFF).toNat else 0
  else if adr ≥ 0xC000 then m.wram.get! (adr &&& 0x1FFF).toNat
  else if adr < 0x8000 then 0
  else if adr < 0xA000 then m.vram.get! (adr &&& 0x1FFF).toNat
  else 0

/-- `x` and `y` agree wherever `un` is 0 -/
def Agree (un x y : Mem) : Prop :=
  Agree1 un.vram x.vram y.vram ∧ Agree1 un.wram x.wram y.wram ∧
  Agree1 un.hram x.hram y.hram ∧ Agree1 un.oam x.oam y.oam

theorem Agree.wr {un x y : Mem} (h : Agree un x y) (s : Sys) (a : UInt16) (v : UInt8) :
    Agree (un.wr s a 0) (x.wr s a v) (y.wr s a v) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold Mem.wr
  repeat' split
  all_goals first
    | exact ⟨h1, h2, h3, h4⟩
    | exact ⟨h1.set _ _, h2, h3, h4⟩
    | exact ⟨h1, h2.set _ _, h3, h4⟩
    | exact ⟨h1, h2, h3.set _ _, h4⟩
    | exact ⟨h1, h2, h3, h4.set _ _⟩

def Mem.clean (un : Mem) : Bool := noneLeft un.vram && noneLeft un.wram && noneLeft un.hram && noneLeft un.oam
theorem Agree.eq {un x y : Mem} (h : Agree un x y) (hn : un.clean = true) : x = y := by
  simp only [Mem.clean, Bool.and_eq_true] at hn
  obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := hn
  cases x; cases y
  simp only [Mem.mk.injEq]
  exact ⟨h.1.eq n1, h.2.1.eq n2, h.2.2.1.eq n3, h.2.2.2.eq n4⟩

section
variable (m : Mem) (s : Sys)

theorem raise_mem (c a) : (s.putMem m).raise c a = (s.raise c a).putMem m := by unfold raise; comm
theorem define_mem (a) : (s.putMem m).define a = (s.define a).putMem m := by unfold define; dsimp only; comm
theorem needDef_mem (a) : (s.putMem m).needDef a = (s.needDef a).putMem m := by
  unfold needDef; exact comm_ite (fun _ => raise_mem ..) (fun _ => rfl)
theorem setJoy_mem (p j) : (s.putMem m).setJoy p j = (s.setJoy p j).putMem m := by unfold setJoy; dsimp only; comm
theorem latch_mem (b) : (s.putMem m).latch b = (s.latch b).putMem m := by
  unfold latch
  have h1 : (if (s.putMem m).clk ≥ frameLen then { s.putMem m with clk := (s.putMem m).clk - frameLen } else s.putMem m)
      = (if s.clk ≥ frameLen then { s with clk := s.clk - frameLen } else s).putMem m := by comm
  dsimp only
  rw [h1]
  generalize (if s.clk ≥ frameLen then { s with clk := s.clk - frameLen } else s) = t
  have h2 : (if (b &&& 3 == 3 || b &&& 12 == 12) = true then (t.putMem m).raise fJoypad b.toUInt16 else t.putMem m)
      = (if (b &&& 3 == 3 || b &&& 12 == 12) = true then t.raise fJoypad b.toUInt16 else t).putMem m :=
    comm_ite (fun _ => raise_mem ..) (fun _ => rfl)
  rw [h2]
  exact setJoy_mem ..
theorem statUpd_mem (en) : (s.putMem m).statUpd en = (s.statUpd en).putMem m := by
  unfold statUpd
  refine comm_ite (fun _ => rfl) (fun _ => ?_)
  dsimp only
  have h1 : (if (en &&& 8 != 0 && (s.putMem m).m3vague) = true then (s.putMem m).raise fMode3 0xFF41 else s.putMem m)
      = (if (en &&& 8 != 0 && s.m3vague) = true then s.raise fMode3 0xFF41 else s).putMem m :=
    comm_ite (fun _ => raise_mem ..) (fun _ => rfl)
  rw [h1]
  generalize (if (en &&& 8 != 0 && s.m3vague) = true then s.raise fMode3 0xFF41 else s) = t
  have h2 : ∀ (c : Bool) (l : Bool), { (if c = true then (t.putMem m).irq 2 else t.putMem m) with statLine := l }
      = ({ (if c = true then t.irq 2 else t) with statLine := l } : Sys).putMem m := by
    intro c l; cases c <;> rfl
  exact h2 _ _
omit m in
theorem objPenalty_off (h : s.lcdc &&& 2 = 0) : s.objPenalty = 0 := by
  unfold objPenalty; simp [h]
theorem startMode3_mem (h : s.lcdc &&& 2 = 0) : (s.putMem m).startMode3 = s.startMode3.putMem m := by
  rw [startMode3_cases, startMode3_cases, objPenalty_off _ h, objPenalty_off _ (show (s.putMem m).lcdc &&& 2 = 0 from h)]; rfl
theorem ppuEvent_mem (h : s.lcdc &&& 2 = 0) : (s.putMem m).ppuEvent = s.ppuEvent.putMem m := by
  unfold ppuEvent
  refine comm_ite (fun _ => rfl) (fun _ => comm_ite (fun _ => comm_ite (fun _ => startMode3_mem _ _ h) (fun _ => rfl)) (fun _ => ?_))
  comm
theorem tE_mem (h : (!s.lcdOn || s.lcdc &&& 2 == 0) = true) : (s.putMem m).tE = s.tE.putMem m := by
  refine comm_ite (fun hon => ?_) (fun _ => rfl)
  have h : s.lcdc &&& 2 = 0 := by rw [show s.lcdOn = true from hon] at h; simpa using h
  have h2 : (s.tB.putMem m).tC = s.tB.tC.putMem m := comm_ite (fun _ => ppuEvent_mem _ _ h) (fun _ => rfl)
  rw [show (s.putMem m).tB = s.tB.putMem m from rfl, h2]
  exact comm_ite (fun _ => statUpd_mem ..) (fun _ => rfl)

/-- `tE` does not start a DMA -/
theorem raise_dma (c a) : (s.raise c a).dmaPend = s.dmaPend ∧ (s.raise c a).dmaPos = s.dmaPos := by
  unfold raise; split <;> exact ⟨rfl, rfl⟩
theorem statUpd_dma (en) : (s.statUpd en).dmaPend = s.dmaPend ∧ (s.statUpd en).dmaPos = s.dmaPos := by
  unfold statUpd
  split
  · exact ⟨rfl, rfl⟩
  · dsimp only
    have h1 : ∀ t : Sys, ∀ c : Bool, (if c = true then t.irq 2 else t).dmaPend = t.dmaPend ∧ (if c = true then t.irq 2 else t).dmaPos = t.dmaPos := by
      intro t c; cases c <;> exact ⟨rfl, rfl⟩
    rw [(h1 _ _).1, (h1 _ _).2]
    split
    · exact raise_dma ..
    · exact ⟨rfl, rfl⟩
theorem ppuEvent_dma : s.ppuEvent.dmaPend = s.dmaPend ∧ s.ppuEvent.dmaPos = s.dmaPos := by
  unfold ppuEvent
  split
  · exact ⟨rfl, rfl⟩
  · split
    · split
      · rw [startMode3_cases]; exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl⟩
theorem tE_dma : s.tE.dmaPend = s.dmaPend ∧ s.tE.dmaPos = s.dmaPos := by
  unfold tE
  split
  · have h1 : ∀ t : Sys, t.tC.dmaPend = t.dmaPend ∧ t.tC.dmaPos = t.dmaPos := by
      intro t; unfold tC; split
      · exact ppuEvent_dma ..
      · exact ⟨rfl, rfl⟩
    have h2 : ∀ t : Sys, t.tD.dmaPend = t.dmaPend ∧ t.tD.dmaPos = t.dmaPos := by
      intro t; unfold tD; split
      · exact statUpd_dma ..
      · exact ⟨rfl, rfl⟩
    exact ⟨(h2 _).1.trans (h1 _).1, (h2 _).2.trans (h1 _).2⟩
  · exact ⟨rfl, rfl⟩
omit m in
theorem tF_off (h1 : s.dmaPend = 0) (h2 : s.dmaPos = 255) : s.tF = s := by
  unfold tF; simp [dmaOn, h1, h2]

theorem tick_mem (h : s.noTimer = true) (hv : s.noVideo = true) : (s.putMem m).tick = s.tick.putMem m := by
  simp only [noVideo, Bool.and_eq_true, beq_iff_eq] at hv
  obtain ⟨⟨h1, h2⟩, h3⟩ := hv
  rw [tick_eq _ h, tick_eq _ (show (s.putMem m).noTimer = true from h)]
  rw [show (s.putMem m).tA = s.tA.putMem m from rfl, tE_mem _ _ (show (!s.tA.lcdOn || s.tA.lcdc &&& 2 == 0) = true from h3)]
  have k := tE_dma s.tA
  have k1 : s.tA.tE.dmaPend = 0 := k.1.trans h1
  have k2 : s.tA.tE.dmaPos = 255 := k.2.trans h2
  rw [tF_off _ k1 k2, tF_off _ (show (s.tA.tE.putMem m).dmaPend = 0 from k1) (show (s.tA.tE.putMem m).dmaPos = 255 from k2)]

theorem readSlow_mem (a) : (s.putMem m).readSlow a = (s.readSlow a).putMem m := by
  unfold readSlow
  repeat' (first | exact raise_mem .. | exact needDef_mem .. | rfl | (refine comm_ite (fun _ => ?_) (fun _ => ?_)))
theorem readFx_mem (a) : (s.putMem m).readFx a = (s.readFx a).putMem m :=
  comm_ite (fun _ => rfl) (fun _ => readSlow_mem ..)
theorem ack_mem (x) : (s.putMem m).ack x = (s.ack x).putMem m := by
  unfold ack
  have h : (if (x != 0 && (s.putMem m).ifl &&& x == 0) = true then (s.putMem m).raise fIntRace 0xFF0F else s.putMem m)
      = (if (x != 0 && s.ifl &&& x == 0) = true then s.raise fIntRace 0xFF0F else s).putMem m :=
    comm_ite (fun _ => raise_mem ..) (fun _ => rfl)
  dsimp only
  rw [h]; rfl
theorem idu_mem (a) : (s.putMem m).idu a = (s.idu a).putMem m := comm_ite (fun _ => raise_mem ..) (fun _ => rfl)
theorem iflag_mem (h : s.noTimer = true) (hv : s.noVideo = true) : (s.putMem m).iflag = s.iflag := by
  rw [iflag_eq, iflag_eq, tick_mem m s h hv]; rfl
theorem hflag_mem (h : s.noTimer = true) (hv : s.noVideo = true) : (s.putMem m).hflag = s.hflag := by
  unfold hflag
  rw [tick_mem m s h hv]; rfl
theorem ioRead_mem (r) : (s.putMem m).ioRead r = s.ioRead r := rfl
end
end Sys
end GB
