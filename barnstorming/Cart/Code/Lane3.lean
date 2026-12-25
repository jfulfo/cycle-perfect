import Cart.Code.Lanes
/-! One round of the loop over the geese, lane 3. -/
namespace Barn.Code
open Barn Mach Mos Atari Sym

variable {K : Nat → Nat} {P : MS → Prop} {S : Barn.State} {v w : Nat}

def lanes3 : List SState := eval_states% (go [0xF75B, 0xF7E7] (named (laneAt 3))).getD []
theorem lanes3_run : go [0xF75B, 0xF7E7] (named (laneAt 3)) = some lanes3 := by decide +kernel

set_option maxHeartbeats 400000 in
theorem lane3_step {s : MS} (hs : SRel rom (env (withA K s.cpu.a) s.ram) (named (laneAt 3)) s) (hb : s.Bytes) (A : Abs s.ram S) (hv : Side v w s.ram)
    (next : ∀ t, SRel rom (env (withA K t.cpu.a) t.ram) (named (laneAt 2)) t → t.Bytes → Abs t.ram (lane3 S s.cpu.a) → t.cpu.a = s.cpu.a / 2 →
      Side v w t.ram → Go K P t) : Then K P s := by
  have name_or : ∀ {t : MS}, SRel rom (env (withA K s.cpu.a) t.ram) (laneAt 2) t → SRel rom (env (withA K t.cpu.a) t.ram) (named (laneAt 2)) t :=
    fun h => name_a h rfl fun i hi => env_lt hi
  lane_round lanes3_run lanes3 S.g3 A.g3 [0x00, 0x6B, 0x63, 0x45, 0x48, 0x50] (laneAt 2) lane3_abs lane3_off 0x6B 0x63 0x45 0x48

end Barn.Code
