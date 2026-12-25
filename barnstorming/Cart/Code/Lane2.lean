import Cart.Code.Lanes
/-! One round of the loop over the geese, lane 2. -/
namespace Barn.Code
open Barn Mach Mos Atari Sym

variable {K : Nat → Nat} {P : MS → Prop} {S : Barn.State} {v w : Nat}

def lanes2 : List SState := eval_states% (go [0xF75B, 0xF7E7] (named (laneAt 2))).getD []
theorem lanes2_run : go [0xF75B, 0xF7E7] (named (laneAt 2)) = some lanes2 := by decide +kernel

set_option maxHeartbeats 400000 in
theorem lane2_step {s : MS} (hs : SRel rom (env (withA K s.cpu.a) s.ram) (named (laneAt 2)) s) (hb : s.Bytes) (A : Abs s.ram S) (hv : Side v w s.ram)
    (next : ∀ t, SRel rom (env (withA K t.cpu.a) t.ram) (named (laneAt 1)) t → t.Bytes → Abs t.ram (lane2 S s.cpu.a) → t.cpu.a = s.cpu.a / 2 →
      Side v w t.ram → Go K P t) : Then K P s := by
  have name_or : ∀ {t : MS}, SRel rom (env (withA K s.cpu.a) t.ram) (laneAt 1) t → SRel rom (env (withA K t.cpu.a) t.ram) (named (laneAt 1)) t :=
    fun h => name_a h rfl fun i hi => env_lt hi
  lane_round lanes2_run lanes2 S.g2 A.g2 [0x00, 0x6A, 0x62, 0x44, 0x47, 0x50] (laneAt 1) lane2_abs lane2_off 0x6A 0x62 0x44 0x47

end Barn.Code
