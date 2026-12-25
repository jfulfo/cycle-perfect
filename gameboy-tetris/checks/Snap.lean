/-
  snap ROM MOVIE COUNT OUT [FILL]: cut the prefix of a movie into COUNT pieces of
  equal length and write the machine states between them to OUT.  They are hints
  for `GB.checkPar`.  The file contains video memory, so data from the ROM: keep
  it in local/ (git-ignored), never commit it.
-/
import GBLean
open GB
def main (args : List String) : IO UInt32 := do
  let romf :: movf :: cnt :: out :: more := args | IO.eprintln "snap ROM MOVIE COUNT OUT [FILL]"; return 2
  let some cnt := cnt.toNat? | return 2
  let fill := (((more[0]?).bind String.toNat?).getD 0).toUInt8
  let rom ← IO.FS.readBinFile romf
  let mv ← IO.ofExcept ((Movie.parse rom (← IO.FS.readBinFile movf)).mapError IO.userError)
  let n := (mv.pre.length + mv.loop.length + cnt - 1) / max cnt 1
  match makeSnaps rom fill mv.pre n with
  | none => IO.eprintln "the prefix fails"; return 1
  | some b =>
    IO.FS.writeBinFile out b
    IO.println s!"{b.size / (4 + snapSize)} snapshots, one every {n} frames, {b.size} bytes"
    return 0
