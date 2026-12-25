import Cartridge.Stages3

/-!
# The theorem about the NTSC cartridge, on a model of the console

"Legal" means: marked neither EARLY (a false start) nor BLOWN.  A false start does cross the line, at 3.37 s in
`CartridgeRuns/Result.lean`.

`no_legal_finish_under_557`, the main theorem: switch the modelled console on with any RAM and register contents, and let both sticks,
both fire buttons, the console switches and every other chip register read anything at any time.  Whenever
the program is about to take its finish branch for a player whose picture cell says neither EARLY nor BLOWN,
that player's clock holds decimal digits that show at least 5.5778 s, so 5.57 on the screen.

This is about the Lean *model* of the processor and the console in `Dragster/Machine`, running the 2048 bytes of
the NTSC cartridge (SHA-1 `944c52de...`, checked in `ntsc_sha1`).  That the model matches the real machine is
tested, not proved.
-/

namespace Dragster.Cartridge
open Dragster Sym Mos Atari

theorem display_logic : ∀ t, t ∈ display → t.pc = 0xF226 → fits keep t logic = true := by
  have h : (display.all fun t => !Nat.beq t.pc 0xF226 || fits keep t logic) = true := by decide +kernel
  intro t ht hpc
  have := List.all_eq_true.mp h t ht
  rw [hpc] at this
  exact this

theorem points_display : ∀ t, t ∈ logic :: display → t ∈ points :=
  fun _ h => List.mem_append.mpr (.inl h)

theorem points_sound {p : Nat} (hp : p < 2) : ∀ t, t ∈ sound p → t ∈ points := by
  intro t h
  rcases two hp with rfl | rfl
  · exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl h)))
  · exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr h)))

theorem World.final {ram : Nat → Nat} (W : World ram) : ∀ p, p < 2 → Final ram p := by
  obtain ⟨p', hp', _, h2, h3⟩ := W
  intro p hp
  rcases two hp with rfl | rfl <;> rcases two hp' with rfl | rfl <;> first | exact h2.final | exact h3.final

theorem World.safe {s : State} (W : World s.ram) (hpc : s.cpu.pc = 0xF226) : Safe s :=
  ⟨fun hh => absurd (hpc.symm.trans hh) (by decide), fun _ => W.final⟩

theorem points_pc : ∀ t, t ∈ points → t.pc ≠ 0xF39E := by
  have h : (points.all fun t => !Nat.beq t.pc 0xF39E) = true := by decide +kernel
  intro t ht hpc
  have := List.all_eq_true.mp h t ht
  rw [hpc] at this
  cases this

theorem World.safe' {s : State} {t : SState} (W : World s.ram) (_ : s.Bytes) (hs : SRel s.ram t s)
    (ht : t ∈ points) : Safe s :=
  ⟨fun hh => absurd (hs.pc.symm.trans hh) (points_pc t ht), fun _ => W.final⟩

/-- The race logic is entered with the frame counter even or odd. -/
theorem logic_steps {s : State} (hb : s.Bytes) (W : World s.ram) (h : SRel s.ram logic s) :
    Steps ntsc Safe J s := by
  have hp : s.ram 1 % 2 < 2 := Nat.mod_lt _ (by decide)
  have h' : SRel s.ram { logic with facts := parity (s.ram 1 % 2) } s := by
    refine ⟨⟨h.regs.a, h.regs.x, h.regs.y, h.regs.sp, h.regs.c, h.regs.z, h.regs.d, h.regs.n⟩, h.pc, h.ram, ?_⟩
    intro e n hm
    cases List.mem_singleton.mp hm
    exact Nat.and_one_is_mod _
  exact closes_sound safe_special (sound_closed _ hp) (List.mem_cons_self ..) h' hb (W.safe h.pc)
    fun t ht u hu hbu ha => .here ⟨hbu, W.congr ha, t, points_sound hp t ht, hu⟩

theorem invariant_closed : Closed ntsc Safe J := by
  intro s ⟨hb, W, t, ht, hs⟩
  have display_steps : t ∈ display → Steps ntsc Safe J s := by
    intro hd
    cases hpc : Nat.beq t.pc 0xF226 with
    | true =>
      have := (fits_sound (display_logic t hd (Nat.eq_of_beq_eq_true hpc)) hs).1
      exact logic_steps hb W this
    | false =>
      exact closes_sound safe_special display_closed (List.mem_filter.mpr ⟨hd, by rw [hpc]; rfl⟩) hs hb (W.safe' hb hs ht)
        fun u hu v hv hbv ha => .here ⟨hbv, W.congr ha, u, points_display u hu, hv⟩
  have sound_steps : ∀ p, p < 2 → t ∈ sound p → Steps ntsc Safe J s := by
    intro p hp hd
    cases hpc : Nat.beq t.pc 0xF29A with
    | true =>
      have : t = { at' 0xF29A p with facts := parity p } := by
        obtain ⟨pc, hm, rfl⟩ := List.mem_map.mp hd
        have : pc = 0xF29A := Nat.eq_of_beq_eq_true hpc
        rw [this]
      exact frame_steps hp (this ▸ hs) hb W
    | false =>
      exact closes_sound safe_special (sound_closed p hp)
        (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hd, by rw [hpc]; rfl⟩)) hs hb (W.safe' hb hs ht)
        fun u hu v hv hbv ha => .here ⟨hbv, W.congr ha, u, points_sound hp u hu, hv⟩
  rcases List.mem_append.mp ht with ht | ht
  · rcases List.mem_cons.mp ht with rfl | ht
    · exact logic_steps hb W hs
    · exact display_steps ht
  · rcases List.mem_append.mp ht with ht | ht
    · exact sound_steps 0 (by decide) ht
    · exact sound_steps 1 (by decide) ht

theorem powerOn_leads {s : State} (h : PowerOn ntsc s) : Go s := by
  obtain ⟨hb, hpc⟩ := h
  have hv : romByte ntsc 0x7FC + 256 * romByte ntsc 0x7FD = 0xF000 := by decide +kernel
  rw [hv] at hpc
  have hs : SRel s.ram powerState s :=
    ⟨⟨Rel.none _, Rel.none _, Rel.none _, Rel.none _, Rel.none _, Rel.none _, Rel.none _, Rel.none _⟩,
      hpc.symm ▸ rfl, fun i e he => by cases he; rfl, fun _ _ h => by cases h⟩
  refine seg_sound safe_special power_ok hs hb (not_finish hs 0xF000 rfl (by decide)) ?_
  intro q hq t h hbt
  simp only [powerPosts, List.mem_singleton] at hq
  subst hq
  have hset := h.sets'
  simp only [selectSets] at hset
  sem at hset
  -- nobody is racing, so the first frame only passes through
  refine seg_sound safe_special (clock_ok 0 (by decide)) h.at_ hbt (not_finish h.at_ 0xF32E rfl (by decide)) ?_
  intro q hq u hu hbu
  have hn := hu.needs'
  have huset := hu.sets'
  simp only [clockPosts, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · sem at hn; omega
  · sem at huset
    simp only [Nat.add_zero] at huset
    have e1 := hu.same 1 (by decide)
    have e41 := hu.same 41 (by decide)
    have e83 := hu.same 83 (by decide)
    have e13 := hu.same 13 (by decide)
    have e51 := hu.same 51 (by decide)
    have e52 := hu.same 52 (by decide)
    exact go_4A4 (by decide) hu.at_ hbu ⟨0, by decide, by omega,
      Lane.done (show u.ram 40 < 32 by omega) (show u.ram 82 ≠ 0 by omega)
        (fun _ _ => ⟨by omega, .inl (show u.ram 51 = 170 by omega)⟩),
      Lane.done (show u.ram 41 < 32 by omega) (show u.ram 83 ≠ 0 by omega)
        (fun _ _ => ⟨by omega, .inl (show u.ram 52 = 170 by omega)⟩)⟩
  · sem at hn; simp only [Nat.add_zero] at hn; omega
  · simp only [Needs, yes, no, zE, negE, cl, lt, E.ev, U.ev, isZero_1, Nat.add_zero] at hn; omega
  · simp only [Needs, yes, no, zE, negE, cl, lt, E.ev, U.ev, isZero_1, Nat.add_zero] at hn; omega

/-- **The program never gets stuck, and never lets anybody finish legally (neither EARLY nor BLOWN) under 5.57.**
About the NTSC cartridge on our model of the console. -/
theorem always_safe {s t : State} (h0 : PowerOn ntsc s) (h : Reachable ntsc s t) :
    Safe t ∧ ∀ io, next ntsc io t ≠ none :=
  reachable_safe invariant_closed (powerOn_leads h0) h

/-- The finish branch is about to be taken for player `p` (0 or 1), who has not been caught at the start
and has not blown the engine. -/
structure LegalFinishAt (t : State) (p : Nat) : Prop where
  pc : t.cpu.pc = 0xF39E
  taken : t.cpu.z = false
  player : t.cpu.x = p
  noPicture : t.ram (84 + p) = 0

/-- **The main theorem**: on our model of the console the NTSC cartridge allows no finish under 5.57 that is
neither EARLY nor BLOWN. -/
theorem no_legal_finish_under_557 {s t : State} {p : Nat} (h0 : PowerOn ntsc s) (h : Reachable ntsc s t)
    (hf : LegalFinishAt t p) : ClockValid t.ram p ∧ 55778 ≤ time t.ram p := by
  obtain ⟨h1, h2, rfl, h4⟩ := hf
  exact (always_safe h0 h).1.1 h1 h2 h4

/-- **A variant that does not say where the finish line is tested, and also allows a blank clock** (`$B3` = `$AA`).  At the start of the game logic, once per
frame, look at a player whose "finished" cell `$D2` is set and whose picture cell `$D4` says neither EARLY
nor BLOWN.  The clock (`$B3`, `$B5`, `$B7`) is blank, as after power-on or Select, or it shows at least
5.5778 s. -/
theorem finished_clock_at_least_557 {s t : State} {p : Nat} (h0 : PowerOn ntsc s) (h : Reachable ntsc s t)
    (hpc : t.cpu.pc = 0xF226) (hp : p < 2) (done : t.ram (82 + p) ≠ 0) (noPicture : t.ram (84 + p) = 0) :
    t.ram (51 + p) = 0xAA ∨ ClockValid t.ram p ∧ 55778 ≤ time t.ram p :=
  ((always_safe h0 h).1.2 hpc p hp done noPicture).2

end Dragster.Cartridge
