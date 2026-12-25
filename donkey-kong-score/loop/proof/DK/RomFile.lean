import Lean
import DK.Sha1
/-!
The bytes of the program ROM are not in this repository.  `rom_file%` reads the user's own files while the modules Rom0 to Rom3 are
compiled, from the folder `$DKROM`, and the kernel checks which files they are.  The idea is from the Dragster proof in this repository.
-/
namespace DK
open Lean Elab Term

elab "rom_file% " f:str : term => do
  let some dir ← IO.getEnv "DKROM" | throwError "set DKROM to the folder with your four ROM files"
  let bytes ← IO.FS.readBinFile s!"{dir}/{f.getString}"
  unless bytes.size == 4096 do throwError "expected 4096 bytes in {f.getString}"
  return mkRawNatLit (bytes.toList.foldr (fun b acc => acc * 256 + b.toNat) 0)
end DK
