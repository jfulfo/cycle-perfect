import DK.TabRead
namespace DK.Row
theorem ground_ok : checkGround () = true := by native_decide
theorem ladder_ok : checkLadder () = true := by native_decide
theorem start_ok : checkStart () = true := by native_decide
end DK.Row
