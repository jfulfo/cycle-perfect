import DK.Top.Proof

/-!
# What is claimed, on one page

On our model of the board, the rivet screen of level 22 (22-6) of arcade Donkey Kong, US set 1, is never completed, whatever the player does.

* `DK.S` is the machine: registers, stack pointer, program counter, memory. `DK.Next s s'`: one step can lead from `s` to `s'`. In a step the processor runs one
  instruction, or the interrupt of the picture comes. Every read of joystick, buttons, coins and switches gives an arbitrary answer, except that two lines are off.
* `DK.goal` is address 1E85, where the program declares a screen without rivets completed. Cell 600A is the mode of the game: 0C = play, 0D = Jumpman has died,
  16 (hexadecimal) = level completed.
* `DK.Ok n s` is written out below: for `n` more steps the mode is only 0C or 0D, and in mode 0C the program is not at `goal`. When the mode has become 0D, this attempt is
  over and nothing more is claimed.
* `DK.StartCond s` is written out below: the program runs its main loop with the ROM of the four files, and the screen has just been started on level 22. `Start` gives the stack, the
  timer (4 steps of 212 frames) and a table of allowed values for every cell of the memory, before (`MA`) or after (`MC`) the bonus life. `StartMove` gives the 59 cells of Jumpman, the
  eight rivets and the hammers, one value each.

**The start condition is an assumption about the game.** That the game starts the screen like this was tested on 679 recorded starts, not proved.
The proof trusts Lean's kernel and, for 35 checks of tables, the Lean compiler.
-/

open DK

/-- From every start, for every number of steps. -/
theorem donkey_kong_22_6_not_completed {s : S} (h : StartCond s) (n : Nat) : Ok n s := not_completed h n

/-- What `Ok` says. -/
theorem what_ok_says (n : Nat) (s : S) : Ok (n + 1) s =
    ((s.m.ram 0x600A = 0x0C ∨ s.m.ram 0x600A = 0x0D) ∧ (s.m.ram 0x600A = 0x0C → s.pc ≠ 0x1E85 ∧ ∀ s', Next s s' → Ok n s')) := rfl

/-- What `StartCond` says. -/
theorem what_start_says (s : S) : StartCond s = ((Start rom Seg.MA.T s ∨ Start rom Seg.MC.T s) ∧ Row.StartMove s.m.ram) := rfl

/-- The four files of the ROM, by their SHA-1. -/
theorem the_rom : Sha1.sha1 rom0 64 = 0xd76ebecfea1af098d843ee7e578e480cd658ac1a ∧ Sha1.sha1 rom1 64 = 0xacb11a8fbdbb3ab46068385fe465f681e3c824bd ∧
    Sha1.sha1 rom2 64 = 0xc7966261f3a1d3296927e0b6ee1c58039fc53c1f ∧ Sha1.sha1 rom3 64 = 0x3fe3599f6fa7c496f782053ddf7bacb453d197c4 := ⟨rom0_sha1, rom1_sha1, rom2_sha1, rom3_sha1⟩
