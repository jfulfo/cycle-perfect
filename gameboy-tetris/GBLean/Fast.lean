/-
  A faster way to compute the replay, proved equal to the original.

  1. While the game waits for the next frame it runs
         LDH A,(n) ; AND A ; JR Z,-5        (7 M-cycles, 3 steps)
     again and again.  Nothing changes but the clocks and the PPU position, so
     many rounds are done at once (`waitN`), and the ticks of the hardware
     meanwhile are done in closed form (`Sys.ticksF`).

  Nothing here is trusted: `framesF_eq` says that the result is the one of
  `Clocked.frames gameBoy`, the function in the theorems, for every input.
-/
import GBLean.Movie
namespace GB
open Replay

/-- `f` applied `n` times -/
def iter {σ : Type} (f : σ → σ) : Nat → σ → σ
  | 0, s => s
  | n + 1, s => iter f n (f s)

theorem iter_add {σ : Type} (f : σ → σ) (m n : Nat) : ∀ s, iter f (m + n) s = iter f n (iter f m s) := by
  induction m with
  | zero => intro s; rw [Nat.zero_add]; rfl
  | succ m ih => intro s; rw [Nat.succ_add]; exact ih (f s)
theorem iter_succ' {σ : Type} (f : σ → σ) (n : Nat) (s : σ) : iter f (n + 1) s = f (iter f n s) := iter_add f n 1 s

namespace Sys

/-! ### Ticks in closed form -/

/-- LCD on, and timer, serial port, STAT interrupt and DMA all idle -/
def calm (s : Sys) : Bool :=
  s.tac &&& 4 == 0 && s.timSt == 0 && s.serN == 0 && s.lcdOn && s.stat == 0 && !s.statLine &&
  s.dmaPend == 0 && s.dmaPos == 255

/-- only the clocks move -/
@[inline] def adv (s : Sys) (k : Nat) : Sys :=
  { s with clk := s.clk + k.toUInt32, div := s.div + 4 * k.toUInt16, cyc := s.cyc + k.toUInt8 }

theorem tick_calm (s : Sys) (h : s.calm = true) :
    s.tick = (let t := { s with clk := s.clk + 1, div := s.div + 4, cyc := s.cyc + 1 }
      if t.cyc == 114 || t.cyc == 21 || t.cyc == 1 then t.ppuEvent else t) := by
  simp only [calm, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  have h4' : (s.lcdc &&& 0x80 != 0) = true := h4
  unfold tick
  simp only [h1, h2, h3, lcdOn, h4', bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ite_false, ite_true]
  have hs : ∀ t : Sys, t.stat = 0 → t.statLine = false → t.dmaPend = 0 → t.dmaPos = 255 →
      (if (((if (t.stat != 0 || t.statLine) = true then t.statUpd t.stat else t) : Sys).dmaPend != 0 ||
          ((if (t.stat != 0 || t.statLine) = true then t.statUpd t.stat else t) : Sys).dmaOn) = true
        then ((if (t.stat != 0 || t.statLine) = true then t.statUpd t.stat else t) : Sys).dmaTick
        else (if (t.stat != 0 || t.statLine) = true then t.statUpd t.stat else t)) = t := by
    intro t a b c d
    simp [a, b, c, d, dmaOn]
  refine hs _ ?_ ?_ ?_ ?_ <;> split <;> first
    | assumption
    | (unfold ppuEvent startMode3 irq; dsimp only; repeat' split
       all_goals assumption)

/-! Position of the PPU.  The four cases of a calm tick: -/

theorem adv_adv (s : Sys) (j k : Nat) : (s.adv j).adv k = s.adv (j + k) := by
  simp only [adv]
  congr 1
  · rw [UInt32.add_assoc, ← UInt32.ofNat_add]
  · rw [UInt16.add_assoc, ← UInt16.mul_add, ← UInt16.ofNat_add]
  · rw [UInt8.add_assoc, ← UInt8.ofNat_add]

theorem adv_zero (s : Sys) : s.adv 0 = s := by
  simp [adv]

theorem calm_adv (s : Sys) (k : Nat) : (s.adv k).calm = s.calm := rfl

theorem u8_succ (c : UInt8) (n : UInt8) (h : c.toNat + 1 ≠ n.toNat) (hc : c.toNat < 255) : (c + 1 == n) = false := by
  rw [beq_eq_false_iff_ne]; intro e; apply h; rw [← e, UInt8.toNat_add]; simp; omega

/-- no event: only the clocks move -/
theorem tick_plain (s : Sys) (h : s.calm = true) (hc : s.cyc.toNat < 113) (h1 : s.cyc.toNat ≠ 20)
    (h0 : s.cyc.toNat = 0 → s.line ≠ 144) : s.tick = s.adv 1 := by
  rw [tick_calm s h]
  have a1 : (s.cyc + 1 == 114) = false := u8_succ _ 114 (by simp; omega) (by omega)
  have a2 : (s.cyc + 1 == 21) = false := u8_succ _ 21 (by simp; omega) (by omega)
  dsimp only
  rw [a1, a2]
  by_cases hz : s.cyc.toNat = 0
  · have hz' : s.cyc = 0 := UInt8.toNat_inj.1 hz
    have hl : (s.line == 144) = false := beq_eq_false_iff_ne.2 (h0 hz)
    simp [ppuEvent, hz', hl, adv]
  · have a3 : (s.cyc + 1 == 1) = false := u8_succ _ 1 (by simp; omega) (by omega)
    simp [a3, adv]

/-- end of a line -/
theorem tick_line (s : Sys) (h : s.calm = true) (hc : s.cyc.toNat = 113) : s.tick =
    { s with clk := s.clk + 1, div := s.div + 4, cyc := 0, first := false, m3u := false
             line := if s.line == 153 then 0 else s.line + 1 } := by
  rw [tick_calm s h]
  have hc' : s.cyc = 113 := UInt8.toNat_inj.1 hc
  simp [ppuEvent, hc']

/-- start of mode 3 -/
theorem tick_start (s : Sys) (h : s.calm = true) (hc : s.cyc.toNat = 20) (hl : s.line < 144) : s.tick =
    startMode3 { s with clk := s.clk + 1, div := s.div + 4, cyc := 21 } := by
  rw [tick_calm s h]
  have hc' : s.cyc = 20 := UInt8.toNat_inj.1 hc
  simp [ppuEvent, hc', hl]

/-- the same M-cycle in vertical blank -/
theorem tick_start' (s : Sys) (h : s.calm = true) (hc : s.cyc.toNat = 20) (hl : ¬ s.line < 144) : s.tick = s.adv 1 := by
  rw [tick_calm s h]
  have hc' : s.cyc = 20 := UInt8.toNat_inj.1 hc
  simp [ppuEvent, hc', hl, adv]

theorem startMode3_calm (s : Sys) : s.startMode3.calm = s.calm := by
  unfold startMode3; dsimp only; split <;> split <;> rfl

/-- `k` M-cycles without an event -/
theorem iter_plain (s : Sys) (h : s.calm = true) (h0 : ¬ (s.cyc.toNat = 0 ∧ s.line.toNat = 144)) : ∀ k,
    ((s.cyc.toNat + k ≤ 20) ∨ (21 ≤ s.cyc.toNat ∧ s.cyc.toNat + k ≤ 113)) → iter tick k s = s.adv k := by
  intro k
  induction k with
  | zero => intro _; rw [adv_zero]; rfl
  | succ k ih =>
    intro hk
    rw [iter_succ', ih (by omega)]
    have hcyc : (s.adv k).cyc.toNat = s.cyc.toNat + k := by
      show (s.cyc + UInt8.ofNat k).toNat = _
      rw [UInt8.toNat_add, UInt8.toNat_ofNat']; omega
    rw [tick_plain (s.adv k) h (by omega) (by omega) ?_, adv_adv]
    intro hz e
    have e' : s.line = 144 := e
    exact h0 ⟨by omega, by rw [e']; rfl⟩

/-- `j` whole lines from M-cycle 21 of one line to M-cycle 21 of another.  Only
the last start of mode 3 leaves a trace. -/
def lines (s : Sys) (j : Nat) : Sys :=
  startMode3 { s with clk := s.clk + (114 * j).toUInt32, div := s.div + 4 * (114 * j).toUInt16, cyc := 21
                      line := s.line + j.toUInt8, first := false, m3u := false }

theorem objPenalty_congr (s t : Sys) (h1 : s.lcdc = t.lcdc) (h2 : s.oam = t.oam) (h3 : s.line = t.line)
    (h4 : s.scx = t.scx) : s.objPenalty = t.objPenalty := by
  unfold objPenalty; rw [h1, h2, h3, h4]

/-- `startMode3` written as one update of four fields -/
theorem startMode3_eq (s : Sys) : s.startMode3 =
    (let extra := (s.scx &&& 7).toNat + s.objPenalty
     let e := if s.first then extra + 2 else extra
     { s with m3i := (64 + (e + 1) / 4).toUInt8, m3late := e % 4 == 1 || e % 4 == 2, m3v := (64 + extra / 4).toUInt8
              m3u := (s.lcdc &&& 0x20 != 0 ||
                (s.undefN != 0 && s.lcdc &&& 2 != 0 && (List.range 160).any fun i => s.undef.get! (0x2080 + i) != 0)) ||
                (s.first && extra % 4 ≥ 2) || s.m3u }) := by
  unfold startMode3; dsimp only
  generalize (s.lcdc &&& 0x20 != 0 || _ : Bool) = p
  cases p <;> simp only [Bool.false_eq_true, ite_false, ite_true, Bool.false_or, Bool.true_or] <;>
    generalize (s.first && _ : Bool) = q <;> cases q <;> rfl

theorem startMode3_over (s : Sys) (c d l : _) :
    startMode3 { startMode3 s with clk := c, div := d, cyc := 21, line := l, first := false, m3u := false } =
    startMode3 { s with clk := c, div := d, cyc := 21, line := l, first := false, m3u := false } := by
  have shape : ∃ a b c' e, startMode3 s = { s with m3i := a, m3late := b, m3v := c', m3u := e } := ⟨_, _, _, _, startMode3_eq s⟩
  obtain ⟨a, b, c', e, hs⟩ := shape
  rw [hs, startMode3_eq, startMode3_eq]
  rw [objPenalty_congr _ { s with clk := c, div := d, cyc := 21, line := l, first := false, m3u := false } rfl rfl rfl rfl]
  rfl

/-- one line -/
theorem iter_line (s : Sys) (h : s.calm = true) (hc : s.cyc.toNat = 21) (hl : s.line.toNat < 143) :
    iter tick 114 s = s.lines 1 := by
  have hc' : s.cyc = 21 := UInt8.toNat_inj.1 hc
  have e1 := iter_plain s h (by omega) 92 (by omega)
  have e2 := tick_line (s.adv 92) h (by show (s.cyc + 92).toNat = 113; rw [hc']; rfl)
  have hl3 : ((s.adv 92).line == 153) = false := by
    rw [beq_eq_false_iff_ne]; intro e; have : s.line = 153 := e; rw [this] at hl; exact absurd hl (by decide)
  rw [hl3] at e2
  have hn : (s.line + 1).toNat = s.line.toNat + 1 := by rw [UInt8.toNat_add]; simp; omega
  generalize hu : (s.adv 92).tick = u at e2
  have hu2 := e2
  have e3 := iter_plain u (by rw [e2]; exact h) (by rw [e2]; show ¬ ((0 : UInt8).toNat = 0 ∧ (s.line + 1).toNat = 144); omega) 20
    (by rw [e2]; exact Or.inl (by show (0 : UInt8).toNat + 20 ≤ 20; decide))
  have e4 := tick_start (u.adv 20) (by rw [e2]; exact h) (by rw [e2]; rfl)
    (by rw [e2]; show s.line + 1 < 144; rw [UInt8.lt_iff_toNat_lt, hn]; show _ < 144; omega)
  rw [show 114 = 92 + (1 + (20 + 1)) from rfl, iter_add, e1, iter_add]
  show iter tick (20 + 1) ((s.adv 92).tick) = _
  rw [hu, iter_succ', e3, e4, e2]
  unfold lines adv
  congr 1
  simp only [Sys.mk.injEq, and_true, true_and]
  refine ⟨?_, ?_, rfl⟩
  · simp only [UInt32.add_assoc]; rfl
  · simp only [UInt16.add_assoc]; rfl

theorem lines_cyc (s : Sys) (j : Nat) : (s.lines j).cyc = 21 := by
  unfold lines startMode3; dsimp only; split <;> split <;> rfl
theorem lines_line (s : Sys) (j : Nat) : (s.lines j).line = s.line + j.toUInt8 := by
  unfold lines startMode3; dsimp only; split <;> split <;> rfl
theorem lines_clk (s : Sys) (j : Nat) : (s.lines j).clk = s.clk + (114 * j).toUInt32 := by
  unfold lines startMode3; dsimp only; split <;> split <;> rfl
theorem lines_div (s : Sys) (j : Nat) : (s.lines j).div = s.div + 4 * (114 * j).toUInt16 := by
  unfold lines startMode3; dsimp only; split <;> split <;> rfl
theorem lines_calm (s : Sys) (j : Nat) : (s.lines j).calm = s.calm := by
  unfold lines; rw [startMode3_calm]; rfl

theorem lines_def (s : Sys) (j : Nat) : s.lines j =
    startMode3 { s with clk := s.clk + (114 * j).toUInt32, div := s.div + 4 * (114 * j).toUInt16, cyc := 21
                        line := s.line + j.toUInt8, first := false, m3u := false } := rfl

/-- many lines -/
theorem iter_lines (s : Sys) (h : s.calm = true) (hc : s.cyc.toNat = 21) : ∀ j, s.line.toNat + (j + 1) < 144 →
    iter tick (114 * (j + 1)) s = s.lines (j + 1) := by
  intro j
  induction j with
  | zero => intro hl; exact iter_line s h hc (by omega)
  | succ j ih =>
    intro hl
    rw [show 114 * (j + 1 + 1) = 114 * (j + 1) + 114 by omega, iter_add, ih (by omega)]
    have hln : (s.lines (j + 1)).line.toNat = s.line.toNat + (j + 1) := by
      rw [lines_line, UInt8.toNat_add]; show (_ + (UInt8.ofNat (j + 1)).toNat) % 256 = _
      rw [UInt8.toNat_ofNat']; omega
    rw [iter_line _ (by rw [lines_calm]; exact h) (by rw [lines_cyc]; rfl) (by omega)]
    have a1 := lines_clk s (j + 1); have a2 := lines_div s (j + 1); have a3 := lines_line s (j + 1)
    have b1 : s.clk + (114 * (j + 1)).toUInt32 + (114 * 1).toUInt32 = s.clk + (114 * (j + 1 + 1)).toUInt32 := by
      rw [show 114 * (j + 1 + 1) = 114 * (j + 1) + 114 * 1 by omega, UInt32.add_assoc, ← UInt32.ofNat_add]
    have b2 : s.div + 4 * (114 * (j + 1)).toUInt16 + 4 * (114 * 1).toUInt16 = s.div + 4 * (114 * (j + 1 + 1)).toUInt16 := by
      rw [show 114 * (j + 1 + 1) = 114 * (j + 1) + 114 * 1 by omega, UInt16.add_assoc, ← UInt16.mul_add, ← UInt16.ofNat_add]
    have b3 : s.line + (j + 1).toUInt8 + (1 : Nat).toUInt8 = s.line + (j + 1 + 1).toUInt8 := by
      rw [UInt8.add_assoc, ← UInt8.ofNat_add]
    rw [lines_def (s.lines (j + 1)) 1, a1, a2, a3, b1, b2, b3, lines_def s (j + 1), startMode3_over]
    rfl

/-- M-cycles until something happens -/
def gap (c l : Nat) : Nat := if c = 0 ∧ l = 144 then 0 else if c < 20 then 20 - c else if c = 20 then 0 else 113 - c

theorem gap_ok (c l k : Nat) (h : gap c l ≠ 0) (hk : k ≤ gap c l) :
    ¬ (c = 0 ∧ l = 144) ∧ ((c + k ≤ 20) ∨ (21 ≤ c ∧ c + k ≤ 113)) := by
  unfold gap at h hk
  split at h
  · exact absurd rfl h
  · next h0 =>
    rw [ite_eq_right h0] at hk
    refine ⟨h0, ?_⟩
    split at h
    · next h1 => rw [ite_eq_left h1] at hk; omega
    · next h1 =>
      rw [ite_eq_right h1] at hk
      split at h
      · exact absurd rfl h
      · next h2 => rw [ite_eq_right h2] at hk; omega

/-- `n` ticks, computed in a few jumps; the first argument bounds the number of jumps -/
def ticksF : Nat → Nat → Sys → Sys
  | 0, n, s => iter tick n s
  | f + 1, n, s =>
    if n = 0 then s
    else if !s.calm then iter tick n s
    else
      let c := s.cyc.toNat
      if c = 21 ∧ 114 ≤ n ∧ s.line.toNat + n / 114 < 144 then ticksF f (n % 114) (s.lines (n / 114))
      else
        let d := gap c s.line.toNat
        if d = 0 then ticksF f (n - 1) s.tick
        else if n ≤ d then s.adv n
        else ticksF f (n - d) (s.adv d)

theorem ticksF_eq : ∀ f n s, ticksF f n s = iter tick n s := by
  intro f
  induction f with
  | zero => intro n s; rfl
  | succ f ih =>
    intro n s
    unfold ticksF
    split
    · next h => rw [h]; rfl
    split
    · rfl
    next hn hc =>
    have hc : s.calm = true := by simpa using hc
    dsimp only
    split
    · next h =>
      obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨j, hj⟩ : ∃ j, n / 114 = j + 1 := ⟨n / 114 - 1, by omega⟩
      rw [ih, hj, ← iter_lines s hc h1 j (by omega), ← iter_add]
      congr 1; omega
    · split
      · rw [ih]; obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rfl
      · next h hd =>
        split
        · next hle =>
          have g := gap_ok _ _ n hd hle
          rw [iter_plain s hc g.1 n g.2]
        · have g := gap_ok _ _ _ hd (Nat.le_refl _)
          rw [ih, ← iter_plain s hc g.1 _ g.2, ← iter_add]
          congr 1; omega

/-! ### What a calm tick leaves alone -/

/-- all fields agree except the clocks (`clk`, `div`) and the PPU position
(`line`, `cyc`, `first`, `m3i`, `m3late`, `m3v`, `m3u`) -/
structure Same (a b : Sys) : Prop where
  rom : a.rom = b.rom
  vram : a.vram = b.vram
  wram : a.wram = b.wram
  oam : a.oam = b.oam
  hram : a.hram = b.hram
  undef : a.undef = b.undef
  undefN : a.undefN = b.undefN
  fault : a.fault = b.fault
  joy : a.joy = b.joy
  p1 : a.p1 = b.p1
  sb : a.sb = b.sb
  sc : a.sc = b.sc
  serN : a.serN = b.serN
  tima : a.tima = b.tima
  tma : a.tma = b.tma
  tac : a.tac = b.tac
  timSt : a.timSt = b.timSt
  ifl : a.ifl = b.ifl
  ier : a.ier = b.ier
  lcdc : a.lcdc = b.lcdc
  stat : a.stat = b.stat
  scy : a.scy = b.scy
  scx : a.scx = b.scx
  lyc : a.lyc = b.lyc
  bgp : a.bgp = b.bgp
  obp0 : a.obp0 = b.obp0
  obp1 : a.obp1 = b.obp1
  wy : a.wy = b.wy
  wx : a.wx = b.wx
  statLine : a.statLine = b.statLine
  lyEq : a.lyEq = b.lyEq
  dma : a.dma = b.dma
  dmaPend : a.dmaPend = b.dmaPend
  dmaSrc : a.dmaSrc = b.dmaSrc
  dmaPos : a.dmaPos = b.dmaPos

theorem Same.rfl' (a : Sys) : Same a a := by constructor <;> rfl
theorem Same.trans {a b c : Sys} (h : Same a b) (g : Same b c) : Same a c where
  rom := h.rom.trans g.rom
  vram := h.vram.trans g.vram
  wram := h.wram.trans g.wram
  oam := h.oam.trans g.oam
  hram := h.hram.trans g.hram
  undef := h.undef.trans g.undef
  undefN := h.undefN.trans g.undefN
  fault := h.fault.trans g.fault
  joy := h.joy.trans g.joy
  p1 := h.p1.trans g.p1
  sb := h.sb.trans g.sb
  sc := h.sc.trans g.sc
  serN := h.serN.trans g.serN
  tima := h.tima.trans g.tima
  tma := h.tma.trans g.tma
  tac := h.tac.trans g.tac
  timSt := h.timSt.trans g.timSt
  ifl := h.ifl.trans g.ifl
  ier := h.ier.trans g.ier
  lcdc := h.lcdc.trans g.lcdc
  stat := h.stat.trans g.stat
  scy := h.scy.trans g.scy
  scx := h.scx.trans g.scx
  lyc := h.lyc.trans g.lyc
  bgp := h.bgp.trans g.bgp
  obp0 := h.obp0.trans g.obp0
  obp1 := h.obp1.trans g.obp1
  wy := h.wy.trans g.wy
  wx := h.wx.trans g.wx
  statLine := h.statLine.trans g.statLine
  lyEq := h.lyEq.trans g.lyEq
  dma := h.dma.trans g.dma
  dmaPend := h.dmaPend.trans g.dmaPend
  dmaSrc := h.dmaSrc.trans g.dmaSrc
  dmaPos := h.dmaPos.trans g.dmaPos

/-- PPU position in the frame -/
def pos (s : Sys) : Nat := 114 * s.line.toNat + s.cyc.toNat

theorem startMode3_same (s : Sys) : Same s.startMode3 s ∧ s.startMode3.line = s.line ∧ s.startMode3.cyc = s.cyc ∧
    s.startMode3.clk = s.clk := by
  rw [startMode3_eq]; exact ⟨by constructor <;> rfl, rfl, rfl, rfl⟩

theorem calm_tick (s : Sys) (h : s.calm = true) (hc : s.cyc.toNat ≤ 113) (h0 : s.pos ≠ 144 * 114)
    (h1 : s.pos + 1 < 154 * 114) :
    Same s.tick s ∧ s.tick.calm = true ∧ s.tick.cyc.toNat ≤ 113 ∧ s.tick.pos = s.pos + 1 ∧ s.tick.clk = s.clk + 1 := by
  unfold pos at h0 h1
  by_cases c1 : s.cyc.toNat = 113
  · have e := tick_line s h c1
    have hl : (s.line == 153) = false := by
      rw [beq_eq_false_iff_ne]; intro e; rw [e, c1] at h1; exact absurd h1 (by decide)
    rw [hl] at e; rw [e]
    refine ⟨by constructor <;> rfl, h, by show (0 : UInt8).toNat ≤ 113; decide, ?_, rfl⟩
    show 114 * (s.line + 1).toNat + (0 : UInt8).toNat = 114 * s.line.toNat + s.cyc.toNat + 1
    rw [UInt8.toNat_add]; simp; omega
  · have hp : s.tick = s.adv 1 → Same s.tick s ∧ s.tick.calm = true ∧ s.tick.cyc.toNat ≤ 113 ∧ s.tick.pos = s.pos + 1 ∧
        s.tick.clk = s.clk + 1 := by
      intro e
      have hcyc : (s.cyc + (1 : Nat).toUInt8).toNat = s.cyc.toNat + 1 := by
        rw [UInt8.toNat_add]; simp; omega
      rw [e]
      refine ⟨by constructor <;> rfl, h, ?_, ?_, rfl⟩
      · show (s.cyc + (1 : Nat).toUInt8).toNat ≤ 113; omega
      · show 114 * s.line.toNat + (s.cyc + (1 : Nat).toUInt8).toNat = _; unfold pos; omega
    by_cases c2 : s.cyc.toNat = 20
    · by_cases c3 : s.line < 144
      · have e := tick_start s h c2 c3
        rw [e]
        have g := startMode3_same { s with clk := s.clk + 1, div := s.div + 4, cyc := 21 }
        refine ⟨g.1.trans (by constructor <;> rfl), by rw [startMode3_calm]; exact h, ?_, ?_, g.2.2.2⟩
        · rw [g.2.2.1]; show (21 : UInt8).toNat ≤ 113; decide
        · unfold pos; rw [g.2.1, g.2.2.1]; show 114 * s.line.toNat + (21 : UInt8).toNat = _
          rw [c2]; rfl
      · exact hp (tick_start' s h c2 c3)
    · refine hp (tick_plain s h (by omega) c2 ?_)
      intro z e; rw [e, z] at h0; exact h0 rfl

/-- from here on `n` ticks do not meet the vertical blank interrupt -/
def clear (s : Sys) (n : Nat) : Prop :=
  s.cyc.toNat ≤ 113 ∧ (s.pos + n < 144 * 114 ∨ (144 * 114 < s.pos ∧ s.pos + n < 154 * 114))

theorem calm_iter (s : Sys) (h : s.calm = true) : ∀ n, s.clear n →
    Same (iter tick n s) s ∧ (iter tick n s).calm = true ∧ (iter tick n s).cyc.toNat ≤ 113 ∧
      (iter tick n s).pos = s.pos + n ∧ (iter tick n s).clk = s.clk + n.toUInt32 := by
  intro n
  induction n with
  | zero => intro hn; exact ⟨Same.rfl' s, h, hn.1, rfl, by show s.clk = s.clk + 0; simp⟩
  | succ n ih =>
    intro hn
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih ⟨hn.1, by have := hn.2; omega⟩
    have hn2 := hn.2
    obtain ⟨j1, j2, j3, j4, j5⟩ := calm_tick _ i2 i3 (by omega) (by omega)
    rw [iter_succ']
    refine ⟨j1.trans i1, j2, j3, by omega, ?_⟩
    rw [j5, i5, UInt32.add_assoc]
    congr 1
    exact (UInt32.ofNat_add n 1).symm

/-- the interrupt bits the CPU sees while nothing happens -/
theorem calm_iflag (s : Sys) (h : s.calm = true) (h0 : s.pos ≠ 144 * 114) : s.iflag = s.ifl := by
  have hq : s.quiet = true := by
    simp only [calm, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨_, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    have : (s.line == 144 && s.cyc == 0) = false := by
      rw [Bool.eq_false_iff]; intro e
      simp only [Bool.and_eq_true, beq_iff_eq] at e
      apply h0; unfold pos; rw [e.1, e.2]; rfl
    simp [quiet, h2, h3, h5, this]
  unfold iflag; rw [hq]; rfl

end Sys
/-! ### One round of the wait loop -/

namespace Core
/-- a step that is an instruction: not halted, no interrupt pending, no EI in effect -/
theorem step_instr (m : Machine) (hh : m.halt = 0) (hi : m.ime ≠ 2) (hp : m.bus.ier &&& m.bus.iflag &&& 0x1F = 0)
    (hr : m.bus.tick.readFx m.pc = m.bus.tick) :
    Machine.step m = Core.exec { m with pc := m.pc + 1, bus := m.bus.tick } (m.bus.tick.peek m.pc) := by
  have e1 : (m.halt == 1) = false := by rw [hh]; rfl
  have e2 : (m.ime == 2) = false := beq_eq_false_iff_ne.2 hi
  have e3 : (Bus.ie m.bus &&& Bus.iflag m.bus &&& 0x1F != 0) = false := by
    show (m.bus.ier &&& m.bus.iflag &&& 0x1F != 0) = false
    rw [hp]; rfl
  have e4 : m.rd m.pc = { m with bus := m.bus.tick } := by
    show { m with bus := (m.bus.tick).readFx m.pc } = _
    rw [hr]
  have e5 : (m.halt == 2) = false := by rw [hh]; rfl
  unfold Machine.step Core.step
  simp only [e1, Bool.false_and, Bool.false_eq_true, ite_false, e3]
  unfold Core.instr
  simp only [e2, e4, e5, Bool.false_and, Bool.false_eq_true, ite_false]
  rfl

theorem exec_ldh (m : Machine) (n : UInt8) (h1 : m.bus.tick.readFx m.pc = m.bus.tick) (hn : m.bus.tick.peek m.pc = n)
    (h2 : m.bus.tick.tick.readFx (0xFF00 ||| n.toUInt16) = m.bus.tick.tick) :
    Core.exec m 0xF0 = { m with a := m.bus.tick.tick.peek (0xFF00 ||| n.toUInt16), pc := m.pc + 1, bus := m.bus.tick.tick } := by
  show (m.imm fun n s => s.read (0xFF00 ||| n.toUInt16) fun v s => { s with a := v }) = _
  unfold imm read
  have e4 : m.rd m.pc = { m with bus := m.bus.tick } := by
    show { m with bus := (m.bus.tick).readFx m.pc } = _
    rw [h1]
  dsimp only
  rw [e4]
  show ({ m with a := _, pc := m.pc + 1, bus := (m.bus.tick.tick).readFx (0xFF00 ||| (m.bus.tick.peek m.pc).toUInt16) } : Machine) = _
  rw [hn, h2]
  show ({ m with a := ((m.bus.tick.tick).readFx (0xFF00 ||| (m.bus.tick.peek m.pc).toUInt16)).peek (0xFF00 ||| (m.bus.tick.peek m.pc).toUInt16), pc := _, bus := _ } : Machine) = _
  rw [hn, h2]

theorem exec_and (m : Machine) (ha : m.a = 0) : Core.exec m 0xA7 = { m with a := 0, f := 0xA0 } := by
  show ({ m with a := m.a &&& m.a, f := Core.flags (m.a &&& m.a == 0) false true false } : Machine) = _
  rw [ha]; rfl

theorem exec_jr (m : Machine) (n : UInt8) (hf : m.f = 0xA0) (h1 : m.bus.tick.readFx m.pc = m.bus.tick)
    (hn : m.bus.tick.peek m.pc = n) :
    Core.exec m 0x28 = { m with pc := m.pc + 1 + sext n, bus := m.bus.tick.tick } := by
  show (m.imm fun off s => if s.cond 1 then s.jrTo off else s) = _
  unfold imm
  have e4 : m.rd m.pc = { m with bus := m.bus.tick } := by
    show { m with bus := (m.bus.tick).readFx m.pc } = _
    rw [h1]
  dsimp only
  rw [e4]
  have e : ∀ s : Machine, s.f = 0xA0 → s.cond 1 = true := by
    intro s h; show (s.f &&& 0x80 != 0) = true; rw [h]; rfl
  refine (ite_eq_left (e _ hf)).trans ?_
  show ({ m with pc := m.pc + 1 + sext (m.bus.tick.peek m.pc), bus := m.bus.tick.tick } : Machine) = _
  rw [hn]
end Core

/-- the machine is at the start of the loop `LDH A,(x); AND A; JR Z,-5`, the byte it
waits for is 0, and no interrupt is pending -/
def waits (m : Machine) (x : UInt8) : Bool :=
  let u := m.bus
  m.a == 0 && m.f == 0xA0 && m.halt == 0 && m.ime != 2 && decide (m.pc.toNat + 4 < 0x8000) &&
  Sys.byteAt u.rom m.pc == 0xF0 && Sys.byteAt u.rom (m.pc + 1) == x && Sys.byteAt u.rom (m.pc + 2) == 0xA7 &&
  Sys.byteAt u.rom (m.pc + 3) == 0x28 && Sys.byteAt u.rom (m.pc + 4) == 0xFB &&
  decide (0x80 ≤ x) && x != 0xFF && Sys.byteAt u.hram ((0xFF00 ||| x.toUInt16) &&& 0x7F) == 0 &&
  (u.undefN == 0 || u.undef.get! (Sys.undefIx (0xFF00 ||| x.toUInt16)).toNat == 0) &&
  u.ier &&& u.ifl &&& 0x1F == 0 && u.calm

namespace Sys
theorem calm_dma (s : Sys) (h : s.calm = true) : s.dmaOn = false := by
  simp only [calm, Bool.and_eq_true, beq_iff_eq] at h
  simp [dmaOn, h.2]

theorem rom_readFx (s : Sys) (h : s.calm = true) (adr : UInt16) (ha : adr < 0x8000) : s.readFx adr = s := by
  unfold readFx; simp [calm_dma s h, ha]
theorem rom_peek (s : Sys) (h : s.calm = true) (adr : UInt16) (ha : adr < 0x8000) : s.peek adr = byteAt s.rom adr := by
  unfold peek; simp [calm_dma s h, ha]

theorem hi_facts : ∀ x : UInt8, 0x80 ≤ x → x ≠ 0xFF →
    let adr : UInt16 := 0xFF00 ||| x.toUInt16
    adr ≥ 0xFF80 ∧ adr ≠ 0xFFFF ∧ ¬ adr < 0x8000 ∧ ¬ adr < 0xFF00 := by
  intro x; revert x
  have : ∀ n : Fin 256, let x : UInt8 := UInt8.ofNat n; 0x80 ≤ x → x ≠ 0xFF →
      let adr : UInt16 := 0xFF00 ||| x.toUInt16
      adr ≥ 0xFF80 ∧ adr ≠ 0xFFFF ∧ ¬ adr < 0x8000 ∧ ¬ adr < 0xFF00 := by decide +kernel
  intro x
  have h := this ⟨x.toNat, x.toNat_lt⟩
  simpa using h

theorem hram_readFx (s : Sys) (h : s.calm = true) (x : UInt8) (h1 : 0x80 ≤ x) (h2 : x ≠ 0xFF)
    (hu : (s.undefN == 0 || s.undef.get! (undefIx (0xFF00 ||| x.toUInt16)).toNat == 0) = true) :
    s.readFx (0xFF00 ||| x.toUInt16) = s := by
  have f := hi_facts x h1 h2
  dsimp only at f
  generalize (0xFF00 ||| x.toUInt16 : UInt16) = adr at f hu ⊢
  obtain ⟨f1, f2, f3, f4⟩ := f
  have hd := calm_dma s h
  unfold readFx readSlow needDef
  simp only [Bool.or_eq_true, beq_iff_eq] at hu
  rcases hu with hu | hu <;> simp [hd, f1, f2, f3, hu]
theorem hram_peek (s : Sys) (h : s.calm = true) (x : UInt8) (h1 : 0x80 ≤ x) (h2 : x ≠ 0xFF) :
    s.peek (0xFF00 ||| x.toUInt16) = byteAt s.hram ((0xFF00 ||| x.toUInt16) &&& 0x7F) := by
  have f := hi_facts x h1 h2
  dsimp only at f
  generalize (0xFF00 ||| x.toUInt16 : UInt16) = adr at f ⊢
  obtain ⟨f1, f2, f3, f4⟩ := f
  unfold peek
  simp [calm_dma s h, f1, f2, f3]
end Sys

/-! ### Rounds of the wait loop -/

/-- the machine after some M-cycles in which only the hardware moved -/
def after (m : Machine) (k : Nat) : Machine := { m with bus := iter Sys.tick k m.bus }

structure Waits (m : Machine) (x : UInt8) : Prop where
  a : m.a = 0
  f : m.f = 0xA0
  halt : m.halt = 0
  ime : m.ime ≠ 2
  pc : m.pc.toNat + 4 < 0x8000
  b0 : Sys.byteAt m.bus.rom m.pc = 0xF0
  b1 : Sys.byteAt m.bus.rom (m.pc + 1) = x
  b2 : Sys.byteAt m.bus.rom (m.pc + 2) = 0xA7
  b3 : Sys.byteAt m.bus.rom (m.pc + 3) = 0x28
  b4 : Sys.byteAt m.bus.rom (m.pc + 4) = 0xFB
  x1 : 0x80 ≤ x
  x2 : x ≠ 0xFF
  v : Sys.byteAt m.bus.hram ((0xFF00 ||| x.toUInt16) &&& 0x7F) = 0
  d : (m.bus.undefN == 0 || m.bus.undef.get! (Sys.undefIx (0xFF00 ||| x.toUInt16)).toNat == 0) = true
  i : m.bus.ier &&& m.bus.ifl &&& 0x1F = 0
  calm : m.bus.calm = true

theorem waits_iff (m : Machine) (x : UInt8) (h : waits m x = true) : Waits m x := by
  unfold waits at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

theorem lo_pc (p : UInt16) (k : UInt16) (hk : k.toNat ≤ 4) (h : p.toNat + 4 < 0x8000) : p + k < 0x8000 := by
  rw [UInt16.lt_iff_toNat_lt, UInt16.toNat_add]; show _ < 0x8000; omega

theorem set_a (m : Machine) (h : m.a = 0) (p : UInt16) (b : Sys) :
    ({ m with a := 0, pc := p, bus := b } : Machine) = { m with pc := p, bus := b } := by
  cases m; cases h; rfl
theorem set_af (m : Machine) (h : m.a = 0) (g : m.f = 0xA0) (p : UInt16) (b : Sys) :
    ({ m with a := 0, f := 0xA0, pc := p, bus := b } : Machine) = { m with pc := p, bus := b } := by
  cases m; cases h; cases g; rfl

set_option maxHeartbeats 1600000 in
/-- the three steps of a round -/
theorem round (m : Machine) (x : UInt8) (h : Waits m x) (hc : m.bus.clear 7) :
    m.step = { m with pc := m.pc + 2, bus := iter Sys.tick 3 m.bus } ∧
    m.step.step = { m with pc := m.pc + 3, bus := iter Sys.tick 4 m.bus } ∧ m.step.step.step = after m 7 := by
  have fact : ∀ j, j ≤ 7 → Sys.Same (iter Sys.tick j m.bus) m.bus ∧ (iter Sys.tick j m.bus).calm = true ∧
      (j < 7 → m.bus.ier &&& (iter Sys.tick j m.bus).iflag &&& 0x1F = 0) := by
    intro j hj
    obtain ⟨c1, c2⟩ := hc
    obtain ⟨i1, i2, i3, i4, _⟩ := Sys.calm_iter m.bus h.calm j ⟨c1, by omega⟩
    refine ⟨i1, i2, fun _ => ?_⟩
    rw [Sys.calm_iflag _ i2 (by omega), i1.ifl]; exact h.i
  have rd : ∀ j, j ≤ 7 → ∀ k : UInt16, k.toNat ≤ 4 →
      (iter Sys.tick j m.bus).readFx (m.pc + k) = iter Sys.tick j m.bus ∧
      (iter Sys.tick j m.bus).peek (m.pc + k) = Sys.byteAt m.bus.rom (m.pc + k) := by
    intro j hj k hk
    have f := fact j hj
    have l := lo_pc m.pc k hk h.pc
    exact ⟨Sys.rom_readFx _ f.2.1 _ l, by rw [Sys.rom_peek _ f.2.1 _ l, f.1.rom]⟩
  have p0 : m.pc + 0 = m.pc := UInt16.add_zero _
  have p2 : m.pc + 1 + 1 = m.pc + 2 := by rw [UInt16.add_assoc]; rfl
  have p3 : m.pc + 2 + 1 = m.pc + 3 := by rw [UInt16.add_assoc]; rfl
  have p4 : m.pc + 3 + 1 = m.pc + 4 := by rw [UInt16.add_assoc]; rfl
  have p5 : m.pc + 4 + 1 + Core.sext 0xFB = m.pc := by
    rw [UInt16.add_assoc, UInt16.add_assoc]
    rw [show (4 + (1 + Core.sext 0xFB) : UInt16) = 0 by decide]; exact UInt16.add_zero _
  -- LDH A,(x)
  have s1 : m.step = { m with pc := m.pc + 2, bus := iter Sys.tick 3 m.bus } := by
    have r0 := rd 1 (by omega) 0 (by decide)
    rw [p0] at r0
    have r1 := rd 2 (by omega) 1 (by decide)
    have f3 := fact 3 (by omega)
    have hd3 : ((iter Sys.tick 3 m.bus).undefN == 0 ||
        (iter Sys.tick 3 m.bus).undef.get! (Sys.undefIx (0xFF00 ||| x.toUInt16)).toNat == 0) = true := by
      rw [f3.1.undefN, f3.1.undef]; exact h.d
    have hf0 := (fact 0 (by omega)).2.2 (by omega)
    have hrf := Sys.hram_readFx _ f3.2.1 x h.x1 h.x2 hd3
    refine (Core.step_instr m h.halt h.ime hf0 r0.1).trans ?_
    show Core.exec { m with pc := m.pc + 1, bus := iter Sys.tick 1 m.bus } ((iter Sys.tick 1 m.bus).peek m.pc) = _
    rw [r0.2, h.b0]
    refine (Core.exec_ldh { m with pc := m.pc + 1, bus := iter Sys.tick 1 m.bus } x r1.1 (r1.2.trans h.b1) hrf).trans ?_
    have e : (iter Sys.tick 3 m.bus).peek (0xFF00 ||| x.toUInt16) = 0 := by
      rw [Sys.hram_peek _ f3.2.1 x h.x1 h.x2, f3.1.hram]; exact h.v
    show ({ m with a := (iter Sys.tick 3 m.bus).peek (0xFF00 ||| x.toUInt16), pc := m.pc + 1 + 1, bus := iter Sys.tick 3 m.bus } : Machine) = _
    rw [e, p2, set_a m h.a]
  -- AND A
  have s2 : m.step.step = { m with pc := m.pc + 3, bus := iter Sys.tick 4 m.bus } := by
    have r0 := rd 4 (by omega) 2 (by decide)
    have f3 := fact 3 (by omega)
    have hi := f3.2.2 (by omega)
    rw [← f3.1.ier] at hi
    rw [s1]
    refine (Core.step_instr { m with pc := m.pc + 2, bus := iter Sys.tick 3 m.bus } h.halt h.ime hi r0.1).trans ?_
    show Core.exec { m with pc := m.pc + 2 + 1, bus := iter Sys.tick 4 m.bus } ((iter Sys.tick 4 m.bus).peek (m.pc + 2)) = _
    rw [r0.2, h.b2, p3]
    refine (Core.exec_and { m with pc := m.pc + 3, bus := iter Sys.tick 4 m.bus } h.a).trans ?_
    show ({ m with a := 0, f := 0xA0, pc := m.pc + 3, bus := iter Sys.tick 4 m.bus } : Machine) = _
    exact set_af m h.a h.f _ _
  refine ⟨s1, s2, ?_⟩
  -- JR Z,-5
  have r0 := rd 5 (by omega) 3 (by decide)
  have r1 := rd 6 (by omega) 4 (by decide)
  have f4 := fact 4 (by omega)
  have hi := f4.2.2 (by omega)
  rw [← f4.1.ier] at hi
  rw [s2]
  refine (Core.step_instr { m with pc := m.pc + 3, bus := iter Sys.tick 4 m.bus } h.halt h.ime hi r0.1).trans ?_
  show Core.exec { m with pc := m.pc + 3 + 1, bus := iter Sys.tick 5 m.bus } ((iter Sys.tick 5 m.bus).peek (m.pc + 3)) = _
  rw [r0.2, h.b3, p4]
  refine (Core.exec_jr { m with pc := m.pc + 4, bus := iter Sys.tick 5 m.bus } 0xFB h.f r1.1 (r1.2.trans h.b4)).trans ?_
  show ({ m with pc := m.pc + 4 + 1 + Core.sext 0xFB, bus := iter Sys.tick 7 m.bus } : Machine) = _
  rw [p5]; rfl

theorem after_waits (m : Machine) (x : UInt8) (h : Waits m x) (k : Nat) (hc : m.bus.clear k) : Waits (after m k) x := by
  obtain ⟨i1, i2, _, _, _⟩ := Sys.calm_iter m.bus h.calm k hc
  constructor
  case a => exact h.a
  case f => exact h.f
  case halt => exact h.halt
  case ime => exact h.ime
  case pc => exact h.pc
  case b0 => show Sys.byteAt (iter Sys.tick k m.bus).rom m.pc = _; rw [i1.rom]; exact h.b0
  case b1 => show Sys.byteAt (iter Sys.tick k m.bus).rom _ = _; rw [i1.rom]; exact h.b1
  case b2 => show Sys.byteAt (iter Sys.tick k m.bus).rom _ = _; rw [i1.rom]; exact h.b2
  case b3 => show Sys.byteAt (iter Sys.tick k m.bus).rom _ = _; rw [i1.rom]; exact h.b3
  case b4 => show Sys.byteAt (iter Sys.tick k m.bus).rom _ = _; rw [i1.rom]; exact h.b4
  case x1 => exact h.x1
  case x2 => exact h.x2
  case v => show Sys.byteAt (iter Sys.tick k m.bus).hram _ = _; rw [i1.hram]; exact h.v
  case d => show ((iter Sys.tick k m.bus).undefN == 0 || (iter Sys.tick k m.bus).undef.get! _ == 0) = true
            rw [i1.undefN, i1.undef]; exact h.d
  case i => show (iter Sys.tick k m.bus).ier &&& (iter Sys.tick k m.bus).ifl &&& 0x1F = 0
            rw [i1.ier, i1.ifl]; exact h.i
  case calm => exact i2

/-- `g` looks at nothing that changes while the game waits: only at registers other
than A, F, PC and at the fields in `Sys.Same` -/
def Blind {α : Type} (g : Machine → α) : Prop := ∀ (m : Machine) (h : UInt16) (u : Sys) (a f : UInt8),
  Sys.Same u m.bus → g { m with a := a, f := f, pc := h, bus := u } = g m

theorem due_false {m : Machine} (h : m.bus.clk.toNat < 17556) : ¬ gameBoy.due m = true := by
  show ¬ (decide (m.bus.clk ≥ frameLen)) = true
  rw [decide_eq_true_eq]; intro e
  have : (17556 : Nat) ≤ m.bus.clk.toNat := UInt32.le_iff_toNat_le.1 e
  omega

section Go
variable (ok : Machine → Bool) (mask : Machine → Nat)

theorem go_succ (k : Nat) (s : Machine) (acc : Nat) : gameBoy.go ok mask (k + 1) s acc =
    if ok s then
      if gameBoy.due s then some (s, acc ||| mask s) else gameBoy.go ok mask k s.step (acc ||| mask s)
    else none := by
  conv => lhs; unfold Clocked.go
  rfl

theorem go_step {k : Nat} {s : Machine} {acc : Nat} (h1 : ok s = true) (h2 : ¬ gameBoy.due s = true) :
    gameBoy.go ok mask (k + 1) s acc = gameBoy.go ok mask k s.step (acc ||| mask s) := by
  conv => lhs; unfold Clocked.go
  rw [ite_eq_left h1]; dsimp only; rw [ite_eq_right h2]; rfl

theorem or_same (a b : Nat) : a ||| b ||| b = a ||| b := by rw [Nat.or_assoc, Nat.or_self]

/-- one round, seen by `go` -/
theorem go_round (hok : Blind ok) (hmask : Blind mask) {k : Nat} {s : Machine} {acc : Nat} {x : UInt8}
    (h : Waits s x) (hc : s.bus.clear 7) (hclk : s.bus.clk.toNat + 7 ≤ 17556) (h1 : ok s = true) :
    gameBoy.go ok mask (k + 3) s acc = gameBoy.go ok mask k (after s 7) (acc ||| mask s) := by
  obtain ⟨r1, r2, r3⟩ := round s x h hc
  have fact : ∀ j, j ≤ 4 → ∀ t : Machine, t.bus = iter Sys.tick j s.bus →
      (∃ (p : UInt16) (a f : UInt8), t = { s with a := a, f := f, pc := p, bus := iter Sys.tick j s.bus }) →
      ok t = true ∧ mask t = mask s ∧ ¬ gameBoy.due t = true := by
    intro j hj t ht hs
    obtain ⟨i1, _, _, _, i5⟩ := Sys.calm_iter s.bus h.calm j ⟨hc.1, by have := hc.2; omega⟩
    obtain ⟨p, a, f, hs⟩ := hs
    refine ⟨by rw [hs, hok s p _ a f i1]; exact h1, by rw [hs]; exact hmask s p _ a f i1, due_false ?_⟩
    rw [ht, i5, UInt32.toNat_add]
    show (s.bus.clk.toNat + (UInt32.ofNat j).toNat) % 4294967296 < _
    rw [UInt32.toNat_ofNat']; omega
  have g0 := fact 0 (by omega) s rfl ⟨s.pc, s.a, s.f, rfl⟩
  have g1 := fact 3 (by omega) s.step (by rw [r1]) ⟨_, s.a, s.f, r1⟩
  have g2 := fact 4 (by omega) s.step.step (by rw [r2]) ⟨_, s.a, s.f, r2⟩
  rw [go_step ok mask h1 g0.2.2, go_step ok mask g1.1 g1.2.2, go_step ok mask g2.1 g2.2.2, r3, g1.2.1, g2.2.1,
    or_same, or_same]

theorem after_add (m : Machine) (j k : Nat) : after (after m j) k = after m (j + k) := by
  unfold after; rw [iter_add]

/-- `n` rounds -/
theorem go_rounds (hok : Blind ok) (hmask : Blind mask) {x : UInt8} : ∀ (n k : Nat) (s : Machine) (acc : Nat),
    Waits s x → s.bus.clear (7 * n) → s.bus.clk.toNat + 7 * n ≤ 17556 → ok s = true →
    gameBoy.go ok mask (k + 3 * n) s (acc ||| mask s) = gameBoy.go ok mask k (after s (7 * n)) (acc ||| mask s) := by
  intro n
  induction n with
  | zero => intro k s acc _ _ _ _; rfl
  | succ n ih =>
    intro k s acc h hc hclk h1
    have hc7 : s.bus.clear 7 := ⟨hc.1, by have := hc.2; omega⟩
    obtain ⟨i1, _, i3, i4, i5⟩ := Sys.calm_iter s.bus h.calm 7 hc7
    have hm : mask (after s 7) = mask s := hmask s s.pc _ s.a s.f i1
    rw [show k + 3 * (n + 1) = (k + 3 * n) + 3 by omega, go_round ok mask hok hmask h hc7 (by omega) h1, or_same]
    have := ih k (after s 7) acc (after_waits s x h 7 hc7) ⟨i3, by
        show (iter Sys.tick 7 s.bus).pos + _ < _ ∨ _ < (iter Sys.tick 7 s.bus).pos ∧ (iter Sys.tick 7 s.bus).pos + _ < _
        rw [i4]; have := hc.2; omega⟩
      (by show (iter Sys.tick 7 s.bus).clk.toNat + _ ≤ _
          rw [i5, UInt32.toNat_add]; show (_ + 7) % 4294967296 + _ ≤ _; omega)
      ((hok s s.pc _ s.a s.f i1).trans h1)
    rw [hm] at this
    rw [this, after_add]; congr 2; omega

/-- how many rounds can be done at once -/
def roundsOf (k : Nat) (m : Machine) : Nat :=
  if m.a == 0 && m.f == 0xA0 && waits m (Sys.byteAt m.bus.rom (m.pc + 1)) && decide (m.bus.cyc.toNat ≤ 113) then
    let p := 114 * m.bus.line.toNat + m.bus.cyc.toNat
    let c := min (17556 - m.bus.clk.toNat) (if p < 16416 then 16415 - p else if p = 16416 then 0 else 17555 - p)
    min (c / 7) (k / 3)
  else 0

/-- `Clocked.go gameBoy`, with the wait loop done in jumps -/
@[specialize] def goF (k : Nat) (s : Machine) (acc : Nat) : Option (Machine × Nat) :=
  match k with
  | 0 => none
  | k + 1 =>
    if ok s then
      let acc := acc ||| mask s
      if s.bus.clk ≥ frameLen then some (s, acc)
      else
        let n := roundsOf (k + 1) s
        if n = 0 then goF k s.step acc
        else goF (k + 1 - 3 * n) { s with bus := Sys.ticksF 16 (7 * n) s.bus } acc
    else none
termination_by k
decreasing_by all_goals omega

theorem goF_eq (hok : Blind ok) (hmask : Blind mask) (k : Nat) (s : Machine) (acc : Nat) :
    goF ok mask k s acc = gameBoy.go ok mask k s acc := by
  induction k using Nat.strongRecOn generalizing s acc with
  | ind k ih =>
    unfold goF
    split
    · rfl
    next k =>
    rw [go_succ]
    by_cases h1 : ok s = true
    · rw [ite_eq_left h1, ite_eq_left h1]; dsimp only
      by_cases h2 : s.bus.clk ≥ frameLen
      · rw [ite_eq_left h2]
        exact (ite_eq_left (show gameBoy.due s = true from decide_eq_true h2)).symm
      · have h2' : ¬ gameBoy.due s = true := fun e => h2 (of_decide_eq_true e)
        rw [ite_eq_right h2, ite_eq_right h2']
        by_cases hn : roundsOf (k + 1) s = 0
        · rw [ite_eq_left hn]; exact ih k (by omega) _ _
        · rw [ite_eq_right hn]
          generalize hN : roundsOf (k + 1) s = n at hn ⊢
          unfold roundsOf at hN
          split at hN
          case isFalse => exact absurd hN.symm hn
          next hw =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
          obtain ⟨⟨_, hw⟩, hcyc⟩ := hw
          have W := waits_iff _ _ hw
          dsimp only at hN
          have hp : (114 * s.bus.line.toNat + s.bus.cyc.toNat) = s.bus.pos := rfl
          rw [hp] at hN
          have b1 : n ≤ (17556 - s.bus.clk.toNat) / 7 := by omega
          have b2 : 3 * n ≤ k + 1 := by omega
          have b3 : s.bus.clear (7 * n) := by
            refine ⟨hcyc, ?_⟩
            split at hN
            · left; omega
            · split at hN
              · omega
              · right; omega
          rw [ih _ (by omega), Sys.ticksF_eq]
          have := go_rounds ok mask hok hmask n (k + 1 - 3 * n) s acc W b3 (by omega) h1
          rw [show k + 1 - 3 * n + 3 * n = k + 1 by omega, go_step ok mask h1 h2', or_same] at this
          exact this.symm
    · rw [ite_eq_right h1, ite_eq_right h1]

/-- `Clocked.frames gameBoy`, faster -/
@[specialize] def framesF (fuel : Nat) : List UInt8 → Machine → Nat → Option (Machine × Nat)
  | [], s, acc => some (s, acc)
  | i :: is, s, acc =>
    if s.bus.clk ≥ frameLen then
      match goF ok mask fuel (s.latch i) acc with
      | some (s', acc') => framesF fuel is s' acc'
      | none => none
    else none

theorem framesF_eq (hok : Blind ok) (hmask : Blind mask) (fuel : Nat) : ∀ is s acc,
    framesF ok mask fuel is s acc = gameBoy.frames ok mask fuel is s acc := by
  intro is
  induction is with
  | nil => intro s acc; rfl
  | cons i is ih =>
    intro s acc
    unfold framesF Clocked.frames
    rw [goF_eq ok mask hok hmask]
    simp only [ih]
    by_cases h : s.bus.clk ≥ frameLen
    · rw [ite_eq_left h, ite_eq_left (show gameBoy.due s = true from decide_eq_true h)]
      generalize hg : gameBoy.go ok mask fuel (s.latch i) acc = g
      rw [show gameBoy.go ok mask fuel (gameBoy.latch s i) acc = g from hg]
      cases g <;> rfl
    · rw [ite_eq_right h, ite_eq_right (show ¬ gameBoy.due s = true from fun e => h (of_decide_eq_true e))]
end Go

theorem blind_noFault : Blind noFault := by
  intro m p u a f h; show (u.fault == 0) = (m.bus.fault == 0); rw [h.fault]
theorem blind_const (n : Nat) : Blind fun _ => n := fun _ _ _ _ _ _ => rfl
theorem blind_holds (w : Watch) : Blind w.holds := by
  intro m p u a f h
  show w.has (if w.adr ≥ 0xFF80 then u.hram.get! _ else u.wram.get! _) = w.has (if w.adr ≥ 0xFF80 then _ else _)
  rw [h.hram, h.wram]
theorem blind_okLoop (ws : List Watch) : Blind (okLoop ws) := by
  intro m p u a f h
  unfold okLoop
  rw [blind_noFault m p u a f h]
  simp only [blind_holds _ m p u a f h]
theorem blind_hitMask : ∀ ws : List Watch, Blind (hitMask ws)
  | [] => fun _ _ _ _ _ _ => rfl
  | w :: ws => by
    intro m p u a f h
    unfold hitMask
    rw [blind_hitMask ws m p u a f h, blind_holds w m p u a f h]

/-- `runPre`, faster -/
def runPreF (rom : ByteArray) (fill : UInt8) (pre : List UInt8) : Option (Machine × Nat) :=
  framesF noFault (fun _ => 0) frameFuel pre (Machine.powerOn rom fill) 0
theorem runPreF_eq (rom : ByteArray) (fill : UInt8) (pre : List UInt8) : runPreF rom fill pre = runPre rom fill pre :=
  framesF_eq _ _ blind_noFault (blind_const 0) _ _ _ _
/-- `runLoop`, faster -/
def runLoopF (ws : List Watch) (loop : List UInt8) (S : Machine) : Option (Machine × Nat) :=
  framesF (okLoop ws) (hitMask ws) frameFuel loop S 0
theorem runLoopF_eq (ws : List Watch) (loop : List UInt8) (S : Machine) : runLoopF ws loop S = runLoop ws loop S :=
  framesF_eq _ _ (blind_okLoop ws) (blind_hitMask ws) _ _ _ _

/-- `check`, faster.  `@[csimp]` with this proof makes the compiler use it wherever
later files mention `check`. -/
def checkF (rom : ByteArray) (fill : UInt8) (mv : Movie) : Bool :=
  !mv.loop.isEmpty && mv.watches.all Watch.valid &&
  match runPreF rom fill mv.pre with
  | none => false
  | some (S, _) =>
    match runLoopF mv.watches mv.loop S with
    | none => false
    | some (S', hits) => decide (S' = S) && allHit mv.watches hits
@[csimp] theorem check_eq_checkF : @check = @checkF := by
  funext rom fill mv
  unfold check checkF
  simp only [runPreF_eq, runLoopF_eq]
  cases runPre rom fill mv.pre with
  | none => rfl
  | some r => obtain ⟨S, a⟩ := r; dsimp only; cases runLoop mv.watches mv.loop S <;> rfl

end GB
