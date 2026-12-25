import Barn.World
/-! Runs the Lean rules next to traces written by `tools/tables/trace.c` (the emulator's RAM after every frame).
Usage: `modelcheck ROM tables.bin trace...`.  The two data files stay outside the repository. -/
open Barn

def loadWorld (rom tab : ByteArray) : World := worldOf (packBytes rom) (packMill tab) (packBarn tab) (packGoose tab)

def b2 (b : Bool) : Nat := b.toNat

/-- Same order as in `tools/tables/trace.c`. -/
def view (s : State) : List Nat :=
  let l (g : Lane) := [g.x, g.copy, g.num, g.typ, g.anim, b2 g.hit, g.tmr]
  [s.f, b2 s.on, b2 s.over, b2 s.fin, s.quiet, s.y, s.vy, s.vx, s.dx, s.dy, s.fx, s.fy, s.x0, s.xb, b2 s.wide, s.idx, b2 s.hit,
   s.tmr, s.kst, s.fall, s.cd, s.left, s.gf, s.gi, s.dc, s.f1, s.f2, s.pa, s.wa] ++ l s.g1 ++ l s.g2 ++ l s.g3

def toInput (n : Nat) : Input :=
  { up := n.testBit 0, down := n.testBit 1, button := n.testBit 4, leftA := n.testBit 5,
    rightA := n.testBit 6, reset := n.testBit 7, other := n.testBit 2 || n.testBit 3 }

def main (args : List String) : IO UInt32 := do
  match args with
  | rom :: tab :: traces =>
    let W := loadWorld (← IO.FS.readBinFile rom) (← IO.FS.readBinFile tab)
    let mut frames := 0
    let mut barns := 0
    let mut fins := 0
    let mut resets := 0
    for p in traces do
      let h ← IO.FS.Handle.mk p .read
      let mut s := powerOn
      let mut n := 0
      repeat
        let line ← h.getLine
        if line.isEmpty then break
        let v := (line.trimAscii.toString.splitOn " ").map String.toNat!
        match v with
        | [] => pure ()
        | i :: want =>
          if i == 9999 then s := powerOn; n := 0
          else
            let s' := frame W s (toInput i)
            if view s' != want then
              IO.println s!"MISMATCH {p} frame {n} input {i}\n before {view s}\n lean {view s'}\n ram  {want}"
              return 1
            if s'.left < s.left then barns := barns + 1
            if s'.fin && !s.fin then
              fins := fins + 1; IO.println s!"{p}: finished in frame {n}"
            if (toInput i).reset then resets := resets + 1
            s := s'; n := n + 1; frames := frames + 1
    IO.println s!"{frames} frames equal; {barns} barns, {resets} resets, {fins} finished games"
    return 0
  | _ => IO.println "usage: modelcheck ROM TABLES TRACE..."; return 1
