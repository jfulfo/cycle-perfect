import Cart.Code.Machine
/-! Shows that `Exec` in `Cart/Code/Machine.lean` is not empty, by carrying it out: this runs the very function `next` of the
theorems on the recorded movies.  The chips answer 0 except for keys, and for the latches what `Chips` asks for (this is checked
before each of these instructions).  After every frame the RAM is compared with the rules. -/
open Barn Barn.Code Mach Mos Atari

/-- Console switches and joystick for one frame. -/
def keysOf (i : Input) : Nat → Nat
  | 256 => 255 - (if i.up then 16 else 0) - (if i.down then 32 else 0) - (if i.other then 64 else 0)
  | 257 => 63 - (if i.reset then 1 else 0) + (if i.leftA then 64 else 0) + (if i.rightA then 128 else 0)
  | 258 => if i.button then 0 else 128
  | _ => 0

/-- `Shows` and `Chips`, as tests. -/
def showsOk (i : Input) (K : Nat → Nat) : Bool :=
  K 256 / 16 % 2 == (!i.up).toNat && K 256 / 32 % 2 == (!i.down).toNat && (K 256 == 255) == (!i.up && !i.down && !i.other) &&
  K 257 % 2 == (!i.reset).toNat && K 257 / 2 % 2 == 1 && K 257 / 64 % 2 == i.leftA.toNat && K 257 / 128 % 2 == i.rightA.toNat &&
  K 258 / 128 % 2 == (!i.button).toNat && K 256 < 256 && K 257 < 256 && K 258 < 256
def chipsOk (K : Nat → Nat) (s : MS) (io : Io) : Bool :=
  io 0x280 % 256 == K 256 && io 0x282 % 256 == K 257 && io 0x0C % 256 == K 258 &&
  (s.cpu.pc != 0xF2F0 || bit7 (s.cpu.a ||| io 0x02 % 256) == gooseTouched s.ram s.cpu.x) &&
  (s.cpu.pc != 0xF485 || bit7 (s.cpu.a ||| io 0x02 % 256) == buildingTouched s.ram)

/-- One instruction with the RAM kept in an array, so that the function does not grow. -/
@[noinline] def ramOf (a : Array Nat) (i : Nat) : Nat := a.getD i 0

partial def toMark (K : Nat → Nat) (s : MS) (n : Nat) : Except String (MS × Nat) :=
  let hit := if s.cpu.pc == 0xF2F0 then gooseTouched s.ram s.cpu.x else if s.cpu.pc == 0xF485 then buildingTouched s.ram else false
  let sticks := K 256; let sw := K 257; let fire := K 258
  let io : Io := fun a => if a == 0x280 then sticks else if a == 0x282 then sw else if a == 0x0C then fire else if a == 2 then (if hit then 128 else 0) else 0
  if (s.cpu.pc == 0xF2F0 || s.cpu.pc == 0xF485) && !chipsOk K s io then .error s!"not legal at {s.cpu.pc}"
  else match next rom io s with
    | none => .error s!"stuck at {s.cpu.pc}"
    | some t =>
      let a := (Array.range 128).map t.ram
      let t : MS := ⟨t.cpu, ramOf a⟩
      if t.cpu.pc == mark then .ok (t, n + 1) else toMark K t (n + 1)

def cellsOf (s : Barn.State) : List (Nat × Nat) :=
  [(1, s.f), (0x4F, s.on.toNat), (0x30, if s.fin then 255 else 0), (0x28, s.quiet), (0x0F, s.y), (0x55, s.vy), (0x56, s.vx), (0x58, s.dx),
   (0x5A, s.fx), (0x59, s.fy), (0x68, s.x0), (0x5F, s.xb), (0x24, s.idx), (0x2C, s.tmr), (0x2A, s.kst), (0x2B, s.fall), (0x52, s.cd),
   (0x50, s.gf), (0x25, s.gi), (0x69, s.g1.x), (0x6A, s.g2.x), (0x6B, s.g3.x), (0x10, s.pa), (0x11, s.wa)]

def play (name : String) (m : Movie) (frames : Nat) (junk : Nat) : IO Bool := do
  let cpu : Cpu := { a := junk, x := junk, y := junk, sp := junk, pc := 0xF000, c := true, z := true, i := true, d := true, n := true, v := true }
  let start : MS := ⟨cpu, fun _ => junk⟩
  match toMark (keysOf {}) start 0 with
  | .error e => IO.println s!"{name}: {e}"; return false
  | .ok (s0, n0) =>
    let mut s := s0; let mut steps := n0; let mut r := powerOn
    for k in [0:frames] do
      let i := m.input k
      let K := keysOf i
      if !showsOk i K then IO.println s!"{name}: keys of frame {k}"; return false
      match toMark K s 0 with
      | .error e => IO.println s!"{name}: frame {k}: {e}"; return false
      | .ok (t, n) =>
        s := t; steps := steps + n
        r := Barn.frame cart r i
        for (c, v) in cellsOf r do
          if s.ram c != v then IO.println s!"{name}: frame {k}: cell {c} is {s.ram c}, the rules say {v}"; return false
        let done := s.ram 0x4F % 2 == 1 && 128 ≤ s.ram 0x30
        if done then
          IO.println s!"{name}: finished in frame {k}, {steps} instructions, RAM equal to the rules after every frame"; return k + 1 == frames
    IO.println s!"{name}: not finished after {frames} frames"; return false

def main : IO UInt32 := do
  let a ← play "igt912" igt912 913 0
  let b ← play "short913" short913 914 255
  return if a && b then 0 else 1
