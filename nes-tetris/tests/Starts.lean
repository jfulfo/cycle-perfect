/- Runs the four checks of NesLean/Starts.lean on tables from files, without a proof.
usage: lake env ... Starts DIR N0 H0 TAB1 TAB2 A|B|C|D WIDTH LO HI   (blocks LO to HI-1 of WIDTH entries)    TAB1: numbers of starts, TAB2: "number place"; DIR as made by tools/pack, with walks.bin -/
import NesLean.Starts
open NES
def ints (f : String) : IO (Array Nat) := do return ((← IO.FS.readFile f).split Char.isWhitespace).toList.filterMap (·.toString.toNat?) |>.toArray
def main (a : List String) : IO UInt32 := do
  let some [d, n0, h0, t1, t2, w, wd, lo, hi] := some a | return 1
  let m ← ints (d ++ "/meta.txt"); let rd (s : String) := IO.FS.readBinFile (d ++ "/" ++ s)
  let f0 ← rd "inp00.bin"
  let D : Data := { rom := ← rd "prg.bin", fill := m[3]!.toUInt8, rule := m[5]!.toUInt8, align := m[4]!.toUInt8, par := m[6]!.toUInt8, vbl := m[7]!.toUInt8,
                    snaps := ← rd "snaps.bin", a := m[0]!, b := m[1]!, k := m[2]!, file := fun _ => f0 }
  let R1 ← ints t1; let q ← ints t2; let R2 := (List.range (q.size / 2)).toArray.map fun i => (q[2 * i]!, q[2 * i + 1]!)
  let walks ← rd "walks.bin"; let n0 := n0.toNat!; let wd := wd.toNat!; let h0 := h0.toNat!; let t0 ← IO.monoMsNow; let mut bad := 0
  for p in List.range' lo.toNat! (hi.toNat! - lo.toNat!) do
    let ok : Bool := match w with
      | "A" => D.checkA n0 R1 R2 wd p | "B" => D.checkB n0 R1 R2 wd p | "C" => D.checkC n0 h0 R2 (segBytes walks) wd p | _ => D.checkD h0
    unless ok do bad := bad + 1; IO.println s!"{w} {p} false"
  IO.println s!"{w} {lo}..{hi}: {bad} false, {(← IO.monoMsNow) - t0} ms"; return if bad = 0 then 0 else 2
