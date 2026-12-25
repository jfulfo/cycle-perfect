import Cartridge.Main

/-!
# What is claimed, on one page

On our model of the console, the NTSC cartridge of Dragster lets nobody finish a legal race with less than 5.5778 s on
the clock. The game shows that as 5.57.

* `ntsc` is the content of `rom/dragster_ntsc.a26`, your own file, read while Lean compiles, as one big number.
  The kernel computes its SHA-1.
* `PowerOn ntsc s`: `s` is the console just switched on, with any contents of RAM and registers.
* `Reachable ntsc s t`: running the cartridge can lead from `s` to `t`. Before every instruction the joysticks,
  buttons, console switches, timer and every other chip register may answer anything at all. That includes all that a
  player can do, and more.
* `LegalFinishAt t p`: the program is about to take its finish branch for player `p` (0 or 1), and that player's picture
  cell is 0. **This is what "legal" means: the game has marked the run neither EARLY (a false start) nor BLOWN (a
  blown engine).** Without that word the claim is false: a false start crosses the line at 3.37 s.
* `time` reads the player's six clock digits from RAM in units of 0.0001 s, and `ClockValid` says they are decimal digits.

The processor is `Dragster/Machine/Cpu.lean`, the console `Dragster/Machine/Atari.lean`. That they match the real
machine is tested, not proved. The proof is checked by Lean's kernel alone, with Lean's three standard axioms.
-/

open Dragster Atari Cartridge

theorem no_legal_dragster_under_557 :
    Sha1.sha1 ntsc 32 = 0x944c52de85464070a946813b050518977750e939 ∧
    ∀ (s t : State) (p : Nat), PowerOn ntsc s → Reachable ntsc s t → LegalFinishAt t p →
      ClockValid t.ram p ∧ 55778 ≤ time t.ram p :=
  ⟨ntsc_sha1, fun _ _ _ h0 h hf => no_legal_finish_under_557 h0 h hf⟩

#print axioms no_legal_dragster_under_557
