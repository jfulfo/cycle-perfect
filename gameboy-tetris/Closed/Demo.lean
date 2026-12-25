/-
  A closed theorem about the demo game: no hypothesis left, but the finite
  check is evaluated by compiled code, so the proof trusts the Lean compiler
  (`native_decide`; the extra axiom is visible in `#print axioms`).

  Needs demo/out/demo.gb and good.gbfm: python3 demo/mkdemo.py demo/out
-/
import GBLean.Embed
namespace GB.Demo

def rom : ByteArray := ofHex (file_hex% "demo/out/demo.gb")
def movie : Movie := movieOf rom (ofHex (file_hex% "demo/out/good.gbfm"))

theorem checked : check rom 0 movie = true := by native_decide

/-- The demo game can be played for ever. -/
theorem forever : ∃ u, PlaysForever rom 0 movie u := check_sound _ _ _ checked

#print axioms forever

end GB.Demo
