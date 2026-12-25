import Lean
import Dragster.Machine.Atari
import Dragster.Machine.Sha1

/-!
# The cartridge

The bytes are not in this repository.  `rom_file%` reads the user's own dump while this file is compiled:
`rom/dragster_ntsc.a26`.
`ntsc_sha1` then has the kernel check which cartridge it is.
-/

namespace Dragster.Cartridge
open Lean Elab Term

elab "rom_file%" : term => do
  let path := "rom/dragster_ntsc.a26"
  let bytes ← IO.FS.readBinFile path
  unless bytes.size == 2048 do throwError "expected 2048 bytes in {path}"
  return mkRawNatLit (bytes.toList.foldr (fun b acc => acc * 256 + b.toNat) 0)

/-- The 2048 bytes as one number, lowest address in the lowest byte. -/
def ntsc : Nat := rom_file%

/-- This is the NTSC cartridge with SHA-1 `944c52de...`. -/
theorem ntsc_sha1 : Sha1.sha1 ntsc 32 = 0x944c52de85464070a946813b050518977750e939 := by decide +kernel

theorem ntsc_size : ntsc < 2 ^ (8 * 2048) := by decide +kernel

end Dragster.Cartridge
