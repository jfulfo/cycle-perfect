import Cart.Code.Whole
import Cart.Main
/-!
# The cartridge from power-on

`Exec inp n s`: the console was switched on with any contents of the RAM and of the processor's registers, it has run the
4096 bytes `rom` one instruction after the other, `s` is its state when the program is at the start of a frame for the
(`n`+1)-th time, and the player's keys in these frames were `inp 0`, `inp 1`, …  Every instruction is one of the 6502's,
with the memory map of the console (`Mach/`); what the chips answer is limited only by `Chips`:

* the joystick, the console switches and bit 7 of the fire button register read as `inp` says, throughout the frame;
* at the four places per picture where the game looks at the collision latches, they say what the contact tables say;
* everything else may read as anything at any time.

A theorem about all `s` with `Exec inp n s` is therefore a theorem about the machine code.
-/
namespace Barn.Code
open Barn Mach Mos Atari Sym

/-- One or more instructions, without passing the start of a frame on the way. -/
inductive Steps (K : Nat → Nat) (s : MS) : MS → Prop
  | one {io : Io} {t : MS} : Chips K s io → next rom io s = some t → Steps K s t
  | more {io : Io} {t u : MS} : Steps K s t → t.cpu.pc ≠ mark → Chips K t io → next rom io t = some u → Steps K s u

/-- The machine at the start of the (`n`+1)-th frame. -/
inductive Exec (inp : Nat → Input) : Nat → MS → Prop
  | power {K : Nat → Nat} {s t : MS} : PowerOn rom s → Steps K s t → t.cpu.pc = mark → Exec inp 0 t
  | frame {K : Nat → Nat} {n : Nat} {s t : MS} : Exec inp n s → Shows (inp n) K → Steps K s t → t.cpu.pc = mark → Exec inp (n + 1) t

/-- In the RAM: play has begun and the tenth barn has been counted. -/
def MFinished (s : MS) : Prop := s.ram 0x4F % 2 = 1 ∧ 128 ≤ s.ram 0x30

variable {K : Nat → Nat} {S : Barn.State}

theorem steps_go {P : MS → Prop} (hP : ∀ s, P s → s.cpu.pc ≠ mark → Then K P s) {s t : MS} (h : Steps K s t) (h0 : Then K P s) : Go K P t := by
  induction h with
  | one hc hn => exact h0.2 _ _ hc hn
  | more _ hm hc hn ih =>
    cases ih with
    | here p => exact (hP _ p hm).2 _ _ hc hn
    | step _ _ f => exact f _ _ hc hn

theorem go_mark {P : MS → Prop} {t : MS} (h : Go K P t) (hm : t.cpu.pc = mark) : P t := by
  cases h with
  | here p => exact p
  | step h _ _ => exact absurd hm h

theorem parts_away : ∀ j, j < 6 → (part j).all (fun τ => !Nat.beq τ.pc mark) = true := by decide +kernel
theorem sound_away : (at' 0xF5BA :: (List.range 6).map soundLoop).all (fun τ => !Nat.beq τ.pc mark) = true := by decide +kernel
theorem wait_away : ([at' 0xF5CC, at' 0xF5D1] : List SState).all (fun τ => !Nat.beq τ.pc mark) = true := by decide +kernel

theorem away {l : List SState} (h : l.all (fun τ => !Nat.beq τ.pc mark) = true) {τ : SState} (hτ : τ ∈ l) {s : MS} {ρ : Nat → Nat}
    (hs : SRel rom ρ τ s) (hm : s.cpu.pc = mark) : False := by
  have := List.all_eq_true.mp h τ hτ
  rw [← hs.pc, hm, Nat.beq_refl] at this
  cases this

/-- The only one of the points that is at the start of a frame. -/
theorem pt_done {s : MS} (h : Pt K S s) (hm : s.cpu.pc = mark) :
    SRel rom (env K s.ram) (at' mark) s ∧ s.Bytes ∧ Abs s.ram (draw cart S) := by
  rcases h with ⟨j, hj, τ, hτ, h, hb, A⟩ | ⟨τ, hτ, h, hb, A⟩ | ⟨τ, hτ, h, hb, A⟩ | ⟨h, hb, A⟩
  · exact (away (parts_away j hj) hτ h hm).elim
  · exact (away sound_away hτ h hm).elim
  · exact (away wait_away hτ h hm).elim
  · exact ⟨h, hb, A⟩

theorem mfinished_iff {s : MS} (A : Abs s.ram S) : MFinished s ↔ Finished S := by
  unfold MFinished Finished
  rw [A.on, A.fin]
  cases S.on <;> cases S.fin <;> decide

/-- What is known at the start of a frame. -/
structure Sync (inp : Nat → Input) (n : Nat) (s : MS) : Prop where
  at_mark : ∀ K, SRel rom (env K s.ram) (at' mark) s
  bytes : s.Bytes
  abs : Abs s.ram (run cart inp n)
  fit : (run cart inp n).fin = false → Fit (run cart inp n)
  on : (run cart inp n).fin = true → (run cart inp n).on = true

theorem any_keys {ram : Nat → Nat} {s : MS} (h : SRel rom (env K ram) (at' mark) s) (K' : Nat → Nat) : SRel rom (env K' ram) (at' mark) s :=
  relit h rfl fun i hi => (env_lt hi).trans (env_lt hi).symm

/-- **The machine code follows the rules**, from power-on up to and including the frame in which the game is first finished. -/
theorem machine_follows {inp : Nat → Input} {n : Nat} {s : MS} (h : Exec inp n s) :
    (∀ k, k < n → ¬ Finished (run cart inp k)) → Sync inp n s := by
  induction h with
  | @power K s t hp hst hm =>
    intro _
    have go := go_mark (steps_go (P := Pt K (fresh 0 0 0 0 true)) (fun _ p hm => pt_after p hm) hst
      (boot_step hp fun t r b A => part_begin (j := 0) (by decide) r b A)) hm
    obtain ⟨r, b, A⟩ := pt_done go hm
    rw [boot_draw] at A
    exact ⟨any_keys r, b, A, fun _ => power_fit, fun h => absurd (show false = true from h) Bool.false_ne_true⟩
  | @frame K n s t _ hK hst hm ih =>
    intro hf
    have I := ih fun k hk => hf k (by omega)
    have f0 : (run cart inp n).fin = false := by
      cases hh : (run cart inp n).fin with
      | false => rfl
      | true => exact absurd ⟨I.on hh, hh⟩ (hf n (by omega))
    have go := go_mark (steps_go (P := Pt K (prep (run cart inp n) (inp n))) (fun _ p hm => pt_after p hm) hst
      (logic_step hK (I.at_mark K) I.bytes I.abs (I.fit f0) f0 fun t r b A => part_begin (j := 0) (by decide) r b A)) hm
    obtain ⟨r, b, A⟩ := pt_done go hm
    rw [← frame_prep] at A
    have T := frame_fit (i := inp n) (I.fit f0) f0
    exact ⟨any_keys r, b, A, T.1, T.2⟩

/-- The machine is finished at the start of frame `n` only if the rules are finished by then. -/
theorem machine_finished {inp : Nat → Input} {n : Nat} {s : MS} (h : Exec inp n s) (hf : MFinished s) :
    ∃ k, k ≤ n ∧ Finished (run cart inp k) := by
  by_cases H : ∀ k, k < n → ¬ Finished (run cart inp k)
  · exact ⟨n, Nat.le_refl _, (mfinished_iff (machine_follows h H).abs).mp hf⟩
  · exact Classical.byContradiction fun h' => H fun k hk hk' => h' ⟨k, by omega, hk'⟩

theorem machine_reaches {inp : Nat → Input} {n : Nat} (hr : FinishesAt cart inp n) {s : MS} (h : Exec inp (n + 1) s) : MFinished s :=
  (mfinished_iff (machine_follows h hr.2).abs).mpr hr.1

/-- The first frame in which the rules are finished. -/
theorem first_finish {inp : Nat → Input} {n : Nat} (h : Finished (run cart inp n)) : ∃ k, k < n ∧ FinishesAt cart inp k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases H : ∃ k, k < n ∧ Finished (run cart inp k)
    · obtain ⟨k, hk, hk'⟩ := H
      obtain ⟨j, hj, hj'⟩ := ih k hk hk'
      exact ⟨j, by omega, hj'⟩
    · cases n with
      | zero => exact absurd (show false = true from h.1) Bool.false_ne_true
      | succ m => exact ⟨m, by omega, h, fun k hk hk' => H ⟨k, hk, hk'⟩⟩

/-- **The program never gets stuck**: from the start of any frame before the finish on, every instruction of that frame can be
carried out, whatever the chips answer (within `Chips`).  So the theorems below are not about runs that break off. -/
theorem machine_runs {inp : Nat → Input} {n : Nat} {s : MS} (h : Exec inp n s) (hf : ∀ k, k ≤ n → ¬ Finished (run cart inp k))
    {K : Nat → Nat} (hK : Shows (inp n) K) {t : MS} (ht : t = s ∨ Steps K s t ∧ t.cpu.pc ≠ mark) (io : Io) (hc : Chips K t io) :
    ∃ u, next rom io t = some u := by
  have I := machine_follows h fun k hk => hf k (by omega)
  have f0 : (run cart inp n).fin = false := by
    cases hh : (run cart inp n).fin with
    | false => rfl
    | true => exact absurd ⟨I.on hh, hh⟩ (hf n (Nat.le_refl _))
  have L : Then K (Pt K (prep (run cart inp n) (inp n))) s :=
    logic_step hK (I.at_mark K) I.bytes I.abs (I.fit f0) f0 fun t r b A => part_begin (j := 0) (by decide) r b A
  rcases ht with rfl | ⟨ht, hm⟩
  · exact L.1 io hc
  · cases steps_go (P := Pt K (prep (run cart inp n) (inp n))) (fun _ p hm => pt_after p hm) ht L with
    | here p => exact (pt_after p hm).1 io hc
    | step _ f _ => exact f io hc

/-- The same from power-on to the first frame. -/
theorem boot_runs {s : MS} (h : PowerOn rom s) {K : Nat → Nat} {t : MS} (ht : t = s ∨ Steps K s t ∧ t.cpu.pc ≠ mark) (io : Io)
    (hc : Chips K t io) : ∃ u, next rom io t = some u := by
  have L : Then K (Pt K (fresh 0 0 0 0 true)) s := boot_step h fun t r b A => part_begin (j := 0) (by decide) r b A
  rcases ht with rfl | ⟨ht, hm⟩
  · exact L.1 io hc
  · cases steps_go (P := Pt K (fresh 0 0 0 0 true)) (fun _ p hm => pt_after p hm) ht L with
    | here p => exact (pt_after p hm).1 io hc
    | step _ f _ => exact f io hc

/-- Every input of the rules can be shown by the three registers. -/
theorem keys_exist (i : Input) : ∃ K, Shows i K := by
  refine ⟨fun n => if n = 256 then 255 - i.up.toNat * 16 - i.down.toNat * 32 - i.other.toNat * 64
    else if n = 257 then 63 - i.reset.toNat + i.leftA.toNat * 64 + i.rightA.toNat * 128 else (!i.button).toNat * 128, ?_⟩
  obtain ⟨up, down, button, leftA, rightA, reset, other⟩ := i
  constructor <;> revert up down button leftA rightA reset other <;> decide

/-- And wherever the accumulator comes with bit 7 clear (the first latch read as 0) there is an answer that `Chips` allows. -/
theorem chips_exist {K : Nat → Nat} (hK : K 256 < 256 ∧ K 257 < 256 ∧ K 258 < 256) {s : MS} (ha : s.cpu.a < 128) : ∃ io, Chips K s io := by
  have key : ∀ b : Bool, bit7 (s.cpu.a ||| b.toNat * 128 % 256) = b := by
    intro b
    have : ∀ a, a < 128 → ∀ b : Bool, bit7 (a ||| b.toNat * 128 % 256) = b := by decide
    exact this _ ha b
  let b : Bool := if s.cpu.pc = 0xF2F0 then gooseTouched s.ram s.cpu.x else buildingTouched s.ram
  refine ⟨fun a => if a = 0x280 then K 256 else if a = 0x282 then K 257 else if a = 0x0C then K 258 else if a = 2 then b.toNat * 128 else 0, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact Nat.mod_eq_of_lt hK.1
  · exact Nat.mod_eq_of_lt hK.2.1
  · exact congrArg bit7 (Nat.mod_eq_of_lt hK.2.2)
  · intro h
    refine (key b).trans ?_
    show (if s.cpu.pc = 0xF2F0 then _ else _) = _
    rw [ite_eq_left h]
  · intro h
    refine (key b).trans ?_
    show (if s.cpu.pc = 0xF2F0 then _ else _) = _
    rw [ite_eq_right (by rw [h]; decide)]

/-! ### The bounds, for the machine code

State `n` is the one after `n` frames, so a finish in movie frame `m` shows in state `m + 1`. -/

/-- **Earliest finish.**  Without Reset in frame 0 the machine is not finished after 912 frames or fewer, whatever is pressed:
the finish is in movie frame 912 at the earliest. -/
theorem machine_finish (inp : Nat → Input) (h0 : (inp 0).reset = false) (n : Nat) (s : MS) (h : Exec inp n s) (hf : MFinished s) : 913 ≤ n := by
  obtain ⟨k, hk, h'⟩ := machine_finished h hf
  obtain ⟨j, hj, h'⟩ := first_finish h'
  have := cart_finish.1 inp j h0 h'
  omega

/-- `igt912` gets there: the machine is finished after 913 frames of it. -/
theorem machine_igt912 (s : MS) (h : Exec igt912.input 913 s) : MFinished s := machine_reaches igt912_finishes h

/-- **Shortest input.**  A movie of 833 frames or fewer, without Reset in frame 0, never finishes the game, however long one waits. -/
theorem machine_length (m : Movie) (h0 : (m.keys 0).reset = false) (hm : m.length ≤ 833) (n : Nat) (s : MS) (h : Exec m.input n s) :
    ¬ MFinished s := by
  intro hf
  obtain ⟨k, _, h'⟩ := machine_finished h hf
  exact cart_length.1 m h0 hm k h'

/-- `short913`, with 834 frames, gets there: the machine is finished after 914 frames. -/
theorem machine_short913 (s : MS) (h : Exec short913.input 914 s) : MFinished s := machine_reaches short913_finishes h

end Barn.Code
