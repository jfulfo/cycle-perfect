import Barn.World
import Barn.Console
/-! Runs the console of `Barn/Console.lean` next to the rules, on the inputs in traces written by `tools/tables/trace.c`, and compares
both with the trace (the C emulator's RAM).  Usage: `linkcheck ROM tables.bin trace...`. -/
open Barn

def toInput (n : Nat) : Input :=
  { up := n.testBit 0, down := n.testBit 1, button := n.testBit 4, leftA := n.testBit 5,
    rightA := n.testBit 6, reset := n.testBit 7, other := n.testBit 2 || n.testBit 3 }

def main (args : List String) : IO UInt32 := do
  match args with
  | rom :: tab :: traces =>
    let bytes ← IO.FS.readBinFile rom
    let tab ← IO.FS.readBinFile tab
    let W := worldOf (packBytes bytes) (packMill tab) (packBarn tab) (packGoose tab)
    let R : Rom := fun a => (bytes.get! a).toNat
    let zero : ByteArray := ⟨Array.replicate 128 0⟩
    let mut frames := 0
    let mut games := 0
    let mut fins := 0
    for p in traces do
      let h ← IO.FS.Handle.mk p .read
      let mut s := powerOn
      let mut m := Con.powerOn R zero
      let mut n := 0
      repeat
        let line ← h.getLine
        if line.isEmpty then break
        match (line.trimAscii.toString.splitOn " ").map String.toNat! with
        | [] => pure ()
        | i :: want =>
          if i == 9999 then s := powerOn; m := Con.powerOn R zero; n := 0; games := games + 1
          else
            let s' := frame W s (toInput i)
            let m' := m.frame R (toInput i)
            if m'.view != s'.view || m'.view != want || m'.jam then
              IO.println s!"MISMATCH {p} frame {n} input {i}\n rules   {s'.view}\n console {m'.view}\n C ram   {want}"
              return 1
            if s'.fin && !s.fin then fins := fins + 1; IO.println s!"{p}: finished in frame {n}"
            s := s'; m := m'; n := n + 1; frames := frames + 1
    IO.println s!"{frames} frames of {games} games equal in console, rules and C emulator; {fins} finished"
    return 0
  | _ => IO.println "usage: linkcheck ROM TABLES TRACE..."; return 1
