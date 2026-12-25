/-
  NES Tetris can be played for ever on our model of the console, from one exact power-on state: the statement, on one page.

  `rom` is the 32 KB program of the cartridge. `Machine.powerOn` is one stated power-on state of the model console: all RAM 0, and
    `rule := 1`   after a taken branch that stays in its page, an interrupt of the picture unit comes one instruction later. A simulation of the
                  processor's transistors and the emulator NesHawk do this; the emulator Mesen 2.1.1 does not (`rule := 0`);
    `align := 0`  the position of the picture relative to the processor, one dot earlier than Mesen's. NesHawk starts there;
    `par := 0`, `vbl := 0`  the parity of the processor's cycles, and the flag of the vertical blank, which is down.
  SPEC.md explains all of it. The theorem says nothing about other starts.

  `nes.run u (s, 0) n` is the console after `n` instructions, together with the number of pictures so far, when `u k` are the buttons held during picture `k`.
-/
import Closed.Tetris.Main
open NES

/-- `rom` is the program of the original cartridge. -/
theorem cartridge : sha1 Tetris.rom = "3ef4b8d6c668c0de0cfdf508dd28e2ad8de9a2e9" := Tetris.rom_sha1

/-- There is an endless list of button presses `u` with which the game, from that power-on state, -/
theorem nes_tetris_forever : ∃ u : Nat → UInt8,
    let c := nes.run u (Machine.powerOn Tetris.rom ⟨Array.replicate 2048 0⟩ (rule := 1) (align := 0) (par := 0) (vbl := 0), 0)
    -- never does anything that the model does not cover,
    (∀ n, 0 < n → (c n).1.bus.fault = 0) ∧
    -- is from some point on always in play, and the curtain of the end of the game never falls,
    (∃ N, ∀ n, N ≤ n → (c n).1.bus.ram.get! 0xC0 = 4 ∧ (c n).1.bus.ram.get! 0x68 ≠ 10) ∧
    -- completes rows again and again,
    (∀ N, ∃ n, N ≤ n ∧ (c n).1.bus.ram.get! 0x56 ≠ 0) ∧
    -- and reaches every picture.
    (∀ F, ∃ n, F ≤ (c n).2) := Tetris.forever
