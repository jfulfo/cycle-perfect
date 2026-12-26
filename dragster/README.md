# Dragster: no legal finish under 5.57

**Dragster cannot be won in less than 5.57 seconds without breaking its rules**, and 5.57 can be reached.

**Status: PROVED (kernel only).** Lean's kernel checked every step, including the SHA-1 of the cartridge. Only Lean's three standard axioms are used; no
`sorry`, no `native_decide`, no Mathlib.

**Statement** ([Statement.lean](Statement.lean), one page). On the NTSC cartridge in our console model there is no legal finish under 5.57 seconds. Whatever is in
memory at power-on, and whatever the joysticks, switches and chips answer at any instruction: when the game is about to let a player finish who is neither
EARLY nor BLOWN, that player's clock shows at least 5.5778.

**Legal** means: the game has marked the run neither EARLY (a false start) nor BLOWN (a blown engine). Without the word the claim is false. A false start does
cross the line, at 3.37 s in the race of `false_start_reached`.

**The bound is exact** ([StatementExact.lean](StatementExact.lean)): one whole race, run by the kernel from power-on, finishes legally with 5.5778, which the
game shows as 5.57.

"The cartridge" is the 2,048-byte file with SHA-1 `944c52de85464070a946813b050518977750e939`. The [paper](paper.pdf) explains the proof in five pages.

## Limits first

- It is a theorem about a **model** of the processor and the console. That the model matches the real machine is tested, not proved. No real console was used.
- NTSC only. For the PAL cartridge there are tests that agree, and no proof.
- Electrical tricks ("frying"), damaged or modified cartridges and other revisions are outside the statement.
- That one RAM cell means EARLY or BLOWN, and that three others are the clock on the screen, comes from reading the program.
- It says what the program allows. It says nothing about how any past time came about.
- [How results are checked](../STATEMENTS.md#how-results-are-checked)

## Check it

You need [elan](https://github.com/leanprover/elan), which installs the right Lean by itself.

```sh
cp YOUR_DUMP rom/dragster_ntsc.a26
sh check.sh            # the bound: 197 s here with LEAN_NUM_THREADS=4 and 4.5 GB; with all 24 threads it passed 7.5 GB
sh check.sh exact      # also the race that reaches it: another 22 minutes with 3 threads, about 2 GB for each
```

The script checks your ROM's SHA-1, builds the theorem and compares statement and axioms with the `.expected` files in `checks/`. Fewer threads need less memory
(`LEAN_NUM_THREADS=1 sh check.sh`). Afterwards `.lake/` contains your ROM: do not share that folder.
The ROM is declared to Lake as an input, so a change of its contents causes a new check, also with a plain `lake build`. The script compares its SHA-1 as well.

Without a ROM, `lake build` proves everything about the written rules (`Dragster/`), including the minimum of 167 clock ticks (5 minutes with 2 threads).

## Files

| | |
|---|---|
| `Statement.lean`, `StatementExact.lean` | the claims, to be read |
| `Dragster/Machine/Cpu.lean`, `Atari.lean` | the model of processor and console: the part you trust |
| `Dragster/Rules.lean` | the rules of the race on a page; a stepping stone, not trusted |
| `Dragster/Cert/`, `Checker.lean`, `Soundness.lean` | the search over the rules, as tables that the kernel checks |
| `Dragster/Machine/Sym.lean`, `SymSound.lean` | symbolic execution of machine code, proved sound |
| `Cartridge/` | the cartridge follows the rules, and the main theorem |
| `CartridgeRuns/` | two whole races run by the kernel |
| `checks/`, `tools/` | tests and generators (`gen_cert.py` and `gen_best.py` need not be trusted) |
| [`search/`](search/README.md) | the comparisons with the emulators Stella and MAME |

## Tests

| what | result |
|---|---|
| SingleStepTests 6502, 151 documented opcodes | 1,510,000 tests, 0 mismatches in registers, flags and RAM |
| rules against the ROM on the model, random races | 25,000 races on the NTSC and PAL cartridges, 10,628,623 steps, 0 mismatches |
| model against Stella, random play | 3,401,904 frames, all RAM and registers. 304 frames differed, in 2 of 2,400 power-ons; both were traced to one wrong entry in our record of the inputs, and with it corrected nothing differed |
| the best race in MAME 0.289 | 05.57, neither EARLY nor BLOWN |
| proof broken on purpose in four ways | does not build |

To repeat two of them:

```sh
lake build lockstep && .lake/build/bin/lockstep rom/dragster_ntsc.a26 replay
.lake/build/bin/lockstep rom/dragster_ntsc.a26 random 11 200      # 65 s; the reported run used 2500 races for each seed
python3 -I tools/sst_convert.py testdata/json testdata/txt && lake build sst && .lake/build/bin/sst testdata/txt/*.txt   # needs SingleStepTests/65x02, 6502/v1
```

These numbers come from the reports of the source projects. For this folder `sh check.sh exact` was run from a clean copy to its end, with 4 threads and 6 GB reserved: both theorems were built again, statements and axioms as published. The replays agreed again too. Of the random races only 200
were repeated (73,347 player steps, 0 mismatches).

## Earlier work

[finegeometer/coq-atari-emulator](https://github.com/finegeometer/coq-atari-emulator) asked this question in 2022: it models the console in Coq, embeds the ROM and states the
5.57 bound about the machine code. Its README says that the proof is not included. The idea to state it that way is theirs. `CartridgeRuns/Result.lean` contains our
transcription of that statement; in our model it needs the exclusion of false starts. We did not run the Coq project.
The same author began the proof itself in December 2023, in Coq with Iris: [finegeometer/dragster-lower-bound](https://github.com/finegeometer/dragster-lower-bound). Its README calls it incomplete. We did not use it.

The rules come from [c0ntracode/dragster-breakdown](https://github.com/c0ntracode/dragster-breakdown) (MIT), which also has an exhaustive search over them. Others had reached the same limit before,
by calculation and search:

- **Omnigamer** modelled the program. The [submission of May 2017](https://tasvideos.org/5517S) has 5.57 and says that 5.51 is not possible in that model. It also says that a complete search was feasible but had not been done.
- **esnard**, [esnard/dragster](https://github.com/esnard/dragster), 8 February 2018: a search with 49,133,488 simulations; its best race is 5.57.
- **MrWint**, [submission of 26 March 2018](https://tasvideos.org/5876S) with Omnigamer and [MrWint/dragster](https://github.com/MrWint/dragster): dynamic programming over a model taken from the disassembly; the times are optimal "from my calculations".

**Another proof of the same bound.** An independent machine-checked proof in Rattle by maxproske, [maxproske/rattle-dragster](https://github.com/maxproske/rattle-dragster), appeared on 24 December 2026 (US time), before this page. It is about the same cartridge, and also shows a run that reaches 5.57. By its text, [PROOF.md](https://github.com/maxproske/rattle-dragster/blob/HEAD/PROOF.md), which we read:

| | rattle-dragster | here |
|---|---|---|
| checked by | Rattle, which the author calls an unaudited research preview | Lean 4.37.1, its kernel only |
| start | any RAM and registers | the same |
| joysticks, switches, timer, video chip | any bytes at all | the same |
| where the clock is read | at the top of the main loop, for a car that is over the line and not disqualified | when the game is about to let a player finish who is neither EARLY nor BLOWN |
| processor model | tested with SingleStepTests, documented instructions | the same, and compared with Stella |
| the race that reaches 5.57 | on the model | on the model; a race with 5.57 was also played in MAME 0.289 |

By now it shows more than the bound, for example that the processor never leaves the cartridge's program, so that no code in the memory can run. We see no point at which one of the two bounds assumes less than the other, but we compared texts, not proofs, and did not run it.

**A third proof.** [Cesssna172/dragster-167](https://github.com/Cesssna172/dragster-167), in Russian, appeared on 25 December 2026. By its README it proves that 167 steps, shown as 5.57, are the minimum, in a model of the game's rules that was derived from the program. It does so twice: by inequalities on paper, without going through the states, and in Lean 4 by another method, with two checks that run through the compiler. One race was also compared with the machine code. An argument that a person can follow on paper is something that our proof does not have. Ours differs in two ways: its statement is about the cartridge's machine code itself, in a model of the console, and Lean's kernel alone checks it. We read the README, not the article or the proofs, and did not run it.
