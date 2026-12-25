/-
  `file_hex% "path"` is the contents of a file as a string of hex digits, read
  while Lean elaborates.  It lets a theorem mention the actual bytes of a file.
-/
import Lean.Elab.Term
import GBLean.Movie
namespace GB
open Lean Elab Term

def hexDigit (c : UInt8) : UInt8 := if c ≥ 97 then c - 87 else c - 48

/-- decode a string of lower-case hex digits -/
def ofHex (s : String) : ByteArray := Id.run do
  let b := s.toUTF8
  let mut r := ByteArray.emptyWithCapacity (b.size / 2)
  for i in [0:b.size / 2] do
    r := r.push (hexDigit (b.get! (2 * i)) * 16 + hexDigit (b.get! (2 * i + 1)))
  return r

elab "file_hex% " p:str : term => do
  let b ← IO.FS.readBinFile p.getString
  let d (n : UInt8) : Char := Nat.digitChar n.toNat
  let ds : List Char := b.toList.flatMap fun (x : UInt8) => [d (x >>> 4), d (x &&& 15)]
  return mkStrLit (String.ofList ds)

/-- a movie from the bytes of a GBFM file; an empty movie if it does not parse -/
def movieOf (rom b : ByteArray) : Movie :=
  match Movie.parse rom b with
  | .ok m => m
  | .error _ => ⟨[], [], []⟩

end GB
