import Cart.Code.Display
/-!
# From the end of the picture to the next frame

`$F57C` to `$F5EA`: goose animation, falling, the vertical sync, the frame counter.
-/
namespace Barn.Code
open Barn Mach Mos Atari Sym

variable {K : Nat → Nat} {P : MS → Prop} {S : Barn.State}

def soundLoop (k : Nat) : SState := { at' 0xF5A7 with x := some (.lit k) }

theorem tail_pass : closes rom mark (memN [0xF585]) 100 keep [at' 0xF57C] [at' 0xF585] = true := by decide +kernel
theorem sound_pass : closes rom mark (memN [0xF5A7, 0xF5BA]) 100 keep ((List.range 6).map soundLoop)
    (at' 0xF5BA :: (List.range 6).map soundLoop) = true := by decide +kernel
theorem wait_pass : closes rom mark (memN [0xF5CC, 0xF5D1]) 100 keep [at' 0xF5CC] [at' 0xF5CC, at' 0xF5D1] = true := by decide +kernel

def anims : List SState := eval_states% (go [0xF5A7] (at' 0xF585)).getD []
theorem anims_run : go [0xF5A7] (at' 0xF585) = some anims := by decide +kernel
def sinks : List SState := eval_states% (go [0xF5CC] (at' 0xF5BA)).getD []
theorem sinks_run : go [0xF5CC] (at' 0xF5BA) = some sinks := by decide +kernel
def syncs : List SState := eval_states% (go [mark] (at' 0xF5D1)).getD []
theorem syncs_run : go [mark] (at' 0xF5D1) = some syncs := by decide +kernel

/-- Goose animation. -/
def drawAnim (s : Barn.State) : Barn.State :=
  let s := if s.f % 8 = 0 then { s with dc := (s.dc + 1) % 8, f1 := cart.gooseAnim ((s.dc + 1) % 8) } else s
  { s with f2 := if s.f % 2 = 1 then 0 else 32 }
/-- A slow plane sinks. -/
def drawSink (s : Barn.State) : Barn.State :=
  { s with y := if s.fall = 0 ∧ s.vx < 10 ∧ s.y < 125 then s.y + 1 else s.y }
/-- The frame counter. -/
def drawCount (s : Barn.State) : Barn.State :=
  { s with f := (s.f + 1) % 256, quiet := if s.f = 255 then (if s.quiet = 255 then 128 else s.quiet + 1) else s.quiet }

theorem anim_step {s : MS} (hs : SRel rom (env K s.ram) (at' 0xF585) s) (hb : s.Bytes) (A : Abs s.ram S)
    (next : ∀ t, SRel rom (env K t.ram) (soundLoop 5) t → t.Bytes → Abs t.ram (drawAnim S) → Go K P t) : Then K P s := by
  refine run_after (chips_holds K) hs hb anims_run fun o ho t ht hbt => ?_
  simp only [anims, List.mem_cons, List.not_mem_nil, or_false] at ho
  have hf := A.f
  have hdc := A.dc
  have b1 := hb.ram 1
  have b2 := hb.ram 0x5C
  rcases ho with rfl | rfl | rfl | rfl
  all_goals
    obtain ⟨h1, hn, hc, e, u⟩ := path (τ := soundLoop 5) [0x5C, 0x71, 0x72] ht rfl rfl rfl
    refine next t h1 hbt ?_
    sem at hn
    sem at hc
    rw [hf] at hn
    try rw [hdc] at hc
    unfold drawAnim
    first
      | rw [ite_eq_left (show S.f % 8 = 0 by omega)]
      | rw [ite_eq_right (show ¬ S.f % 8 = 0 by omega)]
    dsimp only
    first
      | rw [ite_eq_left (show S.f % 2 = 1 by omega)]
      | rw [ite_eq_right (show ¬ S.f % 2 = 1 by omega)]
    keep_abs A e but dc f1 f2
    · dsimp only; first | omega | exact Eq.trans (u _ rfl rfl) A.dc
    · dsimp only
      first
        | exact Eq.trans (u _ rfl rfl) A.f1
        | rw [hc.2.1, tab_anim (i := (S.dc + 1) % 256 % 8) (by omega), show (S.dc + 1) % 256 % 8 = (S.dc + 1) % 8 by omega]
    · dsimp only; omega

theorem sink_step {s : MS} (hs : SRel rom (env K s.ram) (at' 0xF5BA) s) (hb : s.Bytes) (A : Abs s.ram S)
    (next : ∀ t, SRel rom (env K t.ram) (at' 0xF5CC) t → t.Bytes → Abs t.ram (drawSink S) → Go K P t) : Then K P s := by
  refine run_after (chips_holds K) hs hb sinks_run fun o ho t ht hbt => ?_
  simp only [sinks, List.mem_cons, List.not_mem_nil, or_false] at ho
  have h1 := A.fall
  have h2 := A.vx
  have h3 := A.y
  have h4 := A.yR
  rcases ho with rfl | rfl | rfl | rfl
  all_goals
    obtain ⟨g1, hn, hc, e, u⟩ := path (τ := at' 0xF5CC) [0x0F] ht rfl rfl rfl
    refine next t g1 hbt ?_
    sem at hn
    sem at hc
    unfold drawSink
    first
      | rw [ite_eq_left (show S.fall = 0 ∧ S.vx < 10 ∧ S.y < 125 by omega)]
      | rw [ite_eq_right (show ¬ (S.fall = 0 ∧ S.vx < 10 ∧ S.y < 125) by omega)]
    keep_abs A e but y yR
    · dsimp only; first | omega | exact Eq.trans (u _ rfl rfl) A.y
    · dsimp only; omega

theorem count_step {s : MS} (hs : SRel rom (env K s.ram) (at' 0xF5D1) s) (hb : s.Bytes) (A : Abs s.ram S)
    (next : ∀ t, SRel rom (env K t.ram) (at' mark) t → t.Bytes → Abs t.ram (drawCount S) → Go K P t) : Then K P s := by
  refine run_after (chips_holds K) hs hb syncs_run fun o ho t ht hbt => ?_
  simp only [syncs, List.mem_cons, List.not_mem_nil, or_false] at ho
  have h1 := A.f
  have h2 := A.quiet
  have b1 := hb.ram 1
  have b2 := hb.ram 0x28
  rcases ho with rfl | rfl | rfl
  all_goals
    obtain ⟨g1, hn, hc, e, u⟩ := path (τ := at' mark) [0x01, 0x28] ht rfl rfl rfl
    refine next t g1 hbt ?_
    sem at hn
    sem at hc
    unfold drawCount
    first
      | rw [ite_eq_right (show ¬ S.f = 255 by omega)]
      | rw [ite_eq_left (show S.f = 255 by omega), ite_eq_left (show S.quiet = 255 by omega)]
      | rw [ite_eq_left (show S.f = 255 by omega), ite_eq_right (show ¬ S.quiet = 255 by omega)]
    keep_abs A e but f quiet
    · dsimp only; omega
    · dsimp only; first | omega | exact Eq.trans (u _ rfl rfl) A.quiet

end Barn.Code
