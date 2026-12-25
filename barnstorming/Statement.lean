import Cart.Code.Machine

/-!
# What is claimed, on one page

**Atari 2600 Barnstorming, game 1, switched on with any contents of RAM and registers, in our model of the console and under
the assumptions below: whatever is pressed, the game is not finished before movie frame 912, and a movie of 833 frames or
fewer never finishes it. Two movies, printed in `Barn/Movies.lean`, reach these values: `igt912` finishes in frame 912, and
`short913` is 834 frames long and finishes in frame 913.**

What is assumed (`Chips` and `Shows` in `Cart/Code/Base.lean`, printed by `checks/Report.lean`):

* **Contacts.** The game looks at the picture chip's collision latches at four places per picture: at the end of each of the three goose
  lanes and at the end of the building. There they say what the contact tables say. The tables are made from your ROM by
  `tools/tables/maketables.c`, which draws one picture for every entry. They were compared with Stella, not with a real console.
* **Keys hold still within a frame**: joystick, console switches and fire button. A frame begins just after the vertical sync.
* **Select is not pressed**, and **Reset is not pressed in frame 0** (`(inp 0).reset = false`).
* The program is in step with the beam, as in our emulator. This is hidden in the tables: the theorem has no beam.

Everything else that a chip register answers may be anything, at any time, the timer included.

How to read the rest:

* `rom` is the content of `rom/barnstorming.a26`, your own file, read while Lean compiles, as one big number. The kernel computes its SHA-1.
* `Exec inp n s`: from power-on, with the keys `inp 0`, `inp 1`, ... in the frames 0, 1, ..., the program has come to the start of a frame for the
  (`n`+1)-th time, and `s` is the state of processor and RAM there. So a finish in movie frame 912 shows in the state with `n` = 913.
* `MFinished s`: play has begun, and the game has counted the tenth barn.
* `Movie`: a list of frames of pressed keys; nothing is pressed after its end. The difficulty switches are toggles, as in BizHawk's movie files.
* The last two parts say what holds for every run that has come that far. That such runs exist is not part of the theorem. It was
  tested by carrying them out (`checks/MachCheckMain.lean`).

The proof is checked by Lean's kernel alone, with Lean's three standard axioms.
-/

open Barn Barn.Code

theorem barnstorming_bounds :
    Sha1.sha1 rom 64 = 0x372663097b419ced64f44ef743fe8d0af4317f46 ∧
    -- no finish before movie frame 912
    (∀ inp : Nat → Input, (inp 0).reset = false → ∀ n s, Exec inp n s → MFinished s → 913 ≤ n) ∧
    -- no movie of 833 frames or fewer finishes, however long one waits
    (∀ m : Movie, (m.keys 0).reset = false → m.length ≤ 833 → ∀ n s, Exec m.input n s → ¬ MFinished s) ∧
    -- both values are reached
    (igt912.length = 867 ∧ (igt912.keys 0).reset = false ∧ ∀ s, Exec igt912.input 913 s → MFinished s) ∧
    (short913.length = 834 ∧ (short913.keys 0).reset = false ∧ ∀ s, Exec short913.input 914 s → MFinished s) :=
  ⟨rom_sha1, fun inp h0 n s h hf => machine_finish inp h0 n s h hf, fun m h0 hm n s h => machine_length m h0 hm n s h,
    ⟨igt912_length, by decide +kernel, machine_igt912⟩, ⟨short913_length, by decide +kernel, machine_short913⟩⟩

#print axioms barnstorming_bounds
