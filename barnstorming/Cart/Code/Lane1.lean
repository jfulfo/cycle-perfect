import Cart.Code.Lanes
/-! One round of the loop over the geese, lane 1. -/
namespace Barn.Code
open Barn Mach Mos Atari Sym

variable {K : Nat → Nat} {P : MS → Prop} {S : Barn.State} {v w : Nat}

def lanes1 : List SState := eval_states% (go [0xF75B, 0xF7E7] (named (laneAt 1))).getD []
theorem lanes1_run : go [0xF75B, 0xF7E7] (named (laneAt 1)) = some lanes1 := by decide +kernel

set_option maxHeartbeats 400000 in
theorem lane1_step {s : MS} (hs : SRel rom (env (withA K s.cpu.a) s.ram) (named (laneAt 1)) s) (hb : s.Bytes) (A : Abs s.ram S) (hv : Side v w s.ram)
    (next : ∀ t, SRel rom (env K t.ram) (at' 0xF7E7) t → t.Bytes → Abs t.ram (lane1 S s.cpu.a) → t.cpu.a = s.cpu.a / 2 →
      Side v w t.ram → Go K P t) : Then K P s := by
  have name_or : ∀ {t : MS}, SRel rom (env (withA K s.cpu.a) t.ram) (at' 0xF7E7) t → SRel rom (env K t.ram) (at' 0xF7E7) t :=
    fun h => relit h rfl fun i hi => by rw [env_lt hi, env_lt hi]
  lane_round lanes1_run lanes1 S.g1 A.g1 [0x00, 0x69, 0x61, 0x43, 0x46, 0x50] (at' 0xF7E7) lane1_abs lane1_off 0x69 0x61 0x43 0x46

end Barn.Code
