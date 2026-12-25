/-
  NES Tetris can be played for ever from (nearly) every power-on state of our model of the console: the statement.

  Statement.lean names one start. Here the start is any one of the model's: every position of the picture relative to the processor (89,342 dots), either parity of the processor's cycles,
  either value of the flag of the vertical blank, and every content of the 2,048 bytes of RAM, but for one pattern: the bytes 750 to 754 must not all hold 12 34 56 78 9A. That is the mark by
  which the game knows that the console was only reset. The rule for the interrupt after a taken branch is the same as in Statement.lean (`rule := 1`).

  THE BUTTONS DEPEND ON THE START. Registers, video memory, sprites and the registers of the cartridge have the fixed values of SPEC.md.
-/
import Closed.Tetris.MainAll
open NES

theorem nes_tetris_forever_from_every_start : ∀ ram : ByteArray, ram.size = 2048 →
    (∃ i, i < 5 ∧ ram.get! (0x750 + i) ≠ #[0x12, 0x34, 0x56, 0x78, 0x9A][i]!) →
    ∀ pos par vbl : Nat, pos < 89342 → par < 2 → vbl < 2 →
    ∃ u : Nat → UInt8,
      let c := nes.run u (Machine.powerAt Tetris.rom ram (rule := 1) pos.toUInt32 par.toUInt8 vbl.toUInt8, 0)
      -- the game never does anything that the model does not cover,
      (∀ n, 0 < n → (c n).1.bus.fault = 0) ∧
      -- is from some point on always in play, and the curtain of the end of the game never falls,
      (∃ N, ∀ n, N ≤ n → (c n).1.bus.ram.get! 0xC0 = 4 ∧ (c n).1.bus.ram.get! 0x68 ≠ 10) ∧
      -- completes rows again and again,
      (∀ N, ∃ n, N ≤ n ∧ (c n).1.bus.ram.get! 0x56 ≠ 0) ∧
      -- and reaches every picture.
      (∀ F, ∃ n, F ≤ (c n).2) := by
  intro ram size ⟨i, hi, ne⟩
  refine Tetris.forever_all ram size ⟨i, hi, ?_⟩
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => exact ne
