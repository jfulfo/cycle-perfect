import Dragster.Machine.Atari
import Dragster.Replays

/-!
# Running the cartridge next to the written rules (testing, not proof)

`lockstep ROM random SEED RACES`: random races; after every frame both players' RAM is compared with
`Dragster.Race.step`.  `lockstep ROM replay`: the explicit input lists of `Replays.lean` on the cartridge.
The processor is `Mos.step`, as in the theorems; only the RAM is stored in an array, for speed.
-/

open Dragster Dragster.Mos

structure FMem where
  rom : ByteArray
  ram : ByteArray
  io : Nat → Nat

instance : Bus FMem where
  rd m a := match Atari.select a with
    | .rom o => (m.rom.get! o).toNat
    | .ram c => (m.ram.get! c).toNat
    | .chips => m.io a % 256
  wr m a v := match Atari.select a with
    | .ram c => { m with ram := m.ram.set! c (UInt8.ofNat v) }
    | _ => m

structure Vcs where
  cpu : Cpu
  mem : FMem

def Vcs.cell (s : Vcs) (a : Nat) : Nat := (s.mem.ram.get! (a % 128)).toNat

/-- What the players and the console switches do during one frame. -/
structure Ctl where
  fire0 : Bool := false
  fire1 : Bool := false
  /-- active low, as the game reads it: bits 7-4 player 0 (right left down up), 3-0 player 1 -/
  sticks : Nat := 255
  reset : Bool := false
  select : Bool := false

def Ctl.io (c : Ctl) (a : Nat) : Nat :=
  if a = 0x280 then c.sticks
  else if a = 0x282 then 255 - (if c.reset then 1 else 0) - (if c.select then 2 else 0)
  else if a = 0x284 then 0
  else if a = 0x0C then (if c.fire0 then 0x3F else 0xBF)
  else if a = 0x0D then (if c.fire1 then 0x3F else 0xBF)
  else 0

/-- Seen while running one frame: which player crossed the finish branch `$F39E`, taken. -/
structure Seen where
  finish : Option Nat := none
  steps : Nat := 0

/-- Run from the top of the main loop (`$F016`) to its next visit. -/
partial def frame (c : Ctl) (s : Vcs) : Except String (Vcs × Seen) :=
  let rec go (s : Vcs) (seen : Seen) : Except String (Vcs × Seen) :=
    if seen.steps > 100000 then .error "frame does not end" else
    let seen := if s.cpu.pc = 0xF39E && !s.cpu.z then { seen with finish := some s.cpu.x } else seen
    match step s.cpu s.mem with
    | none => .error s!"undocumented opcode at {s.cpu.pc}"
    | some (t, m) =>
      if t.pc = 0xF016 then .ok (⟨t, m⟩, seen) else go ⟨t, m⟩ { seen with steps := seen.steps + 1 }
  go { s with mem := { s.mem with io := c.io } } {}

def powerOn (rom : ByteArray) (junk : Nat) : Vcs :=
  { cpu := ⟨junk, junk, junk, junk, 0xF000, true, false, false, true, true, false⟩
    mem := ⟨rom, ByteArray.mk (Array.replicate 128 (UInt8.ofNat junk)), fun _ => 0⟩ }

def bcd (b : Nat) : Option Nat := if b / 16 < 10 && b % 16 < 10 then some (b / 16 * 10 + b % 16) else none

/-- The game clock of player `p`, in units of 0.0001 s. -/
def timer (s : Vcs) (p : Nat) : Option Nat := do
  return (← bcd (s.cell (0xB3 + p))) * 10000 + (← bcd (s.cell (0xB5 + p))) * 100 + (← bcd (s.cell (0xB7 + p)))

/-- Does player `p`'s RAM say the same as the rules? -/
def agrees (s : Vcs) (p : Nat) (started : Bool) (r : Race) : Bool :=
  let c a := s.cell (a + p)
  let early := c 0xD4 == 0x1D
  match r.status with
  | .racing =>
    c 0xD2 == 0 && c 0xCE == 0 && early == r.early && (r.early || c 0xD4 == 0) &&
    c 0xA8 == r.car.rpm && c 0xCC == r.car.gear + (if r.car.clutch then 128 else 0) &&
    c 0xD6 == (if r.car.held then 0 else 4) && c 0xC0 == r.car.speed &&
    c 0xBA * 256 + c 0xC2 == r.dist && (!started || timer s p == some (r.clock * tick))
  | .finished => c 0xD2 != 0 && early == r.early && c 0xBA * 256 + c 0xC2 == r.dist && timer s p == some (r.clock * tick)
  | .blown => c 0xD4 != 0 && c 0xCE != 0 && c 0xA8 == 0
  | .timedOut => c 0xD2 != 0 && c 0xB3 == 0x99 && c 0xB5 == 0x99

def rand (g : UInt64) : UInt64 × Nat :=
  let g := g ^^^ (g <<< 13); let g := g ^^^ (g >>> 7); let g := g ^^^ (g <<< 17)
  (g, (g >>> 11).toNat)

structure Tally where
  frames : Nat := 0
  steps : Nat := 0
  finished : Nat := 0
  early : Nat := 0
  blown : Nat := 0
  timedOut : Nat := 0
  carried : Nat := 0
  tiltSteps : Nat := 0
  starts : List (Nat × Nat) := []
  best : Nat := 100000

/-- One player's run in the rules. -/
structure Lane where
  start : Start
  k : Nat
  race : Race

def randomRaces (rom : ByteArray) (seed races : Nat) : IO UInt32 := do
  let mut g : UInt64 := UInt64.ofNat (seed * 7919 + 12345678912345)
  let mut t : Tally := {}
  let mut s := powerOn rom (seed % 256)
  -- to the first main loop
  for _ in [0:2000] do
    if s.cpu.pc ≠ 0xF016 then
      match step s.cpu s.mem with
      | some (c, m) => s := ⟨c, m⟩
      | none => throw (IO.userError "stuck at power-on")
  for _ in [0:races] do
    -- maybe change the game number, then wait a little and press Reset
    let (g1, a) := rand g; let (g2, b) := rand g1; let (g3, policy) := rand g2; g := g3
    let mut lanes : Array (Option Lane) := #[none, none]
    let pre := (if a % 5 = 0 then List.replicate 1 ({ select := true } : Ctl) else []) ++
      List.replicate (b % 17) {} ++ [{ reset := true }]
    for c in pre do
      match frame c s with
      | .ok (s', _) => s := s'
      | .error e => throw (IO.userError e)
    let long := policy % 40 = 0
    let maxFrames := if long then 6400 else 420 + policy % 700
    let mut held : Array Bool := #[false, false]
    for _ in [0:maxFrames] do
      let p := s.cell 0x81 % 2
      -- choose inputs: rev while it is safe, shift now and then, with noise that depends on the race
      let mut fires := #[false, false]
      for q in [0, 1] do
        let (g1, u) := rand g; let (g2, w) := rand g1; g := g2
        let rpm := s.cell (0xA8 + q)
        let noise := [0, 1, 5, 20, 50][(policy / 64 + q) % 5]!
        let safe := rpm < (if s.cell (0xCC + q) % 128 = 0 || s.cell (0xCC + q) ≥ 128 then 29 else 31)
        fires := fires.set! q (if u % 100 < noise then w % 2 = 0 else safe && !long)
        let countdown := s.cell 0x8D ≠ 0
        let mayShift := !countdown || policy % 3 = 0
        if held[q]! then
          if mayShift && w / 2 % 3 ≠ 0 then held := held.set! q false
        else if w / 8 % (if countdown then 60 else 6 + policy / 1024 % 40) = 0 && !long then
          held := held.set! q true
      let (g1, u) := rand g; g := g1
      -- the unused directions are random, except "right" alone, which would restart the race
      let nib (q : Nat) : Nat := (if held[q]! then 0 else 4) + 8 + (u >>> (2 * q)) % 4
      let c : Ctl := { fire0 := fires[0]!, fire1 := fires[1]!, sticks := nib 0 * 16 + nib 1 }
      -- the rules' step for player p
      let lane := match lanes[p]! with
        | some l => l
        | none =>
          let st : Start := ⟨(s.cell 0x81 + 1) % 256, s.cell 0x8D - 1, Fin.ofNat 32 (s.cell (0xA8 + p))⟩
          ⟨st, 0, Race.initial st.rpm⟩
      if lane.k = 0 then
        t := { t with starts := if t.starts.contains (lane.start.frame % 16, lane.start.countdown) then t.starts
                        else (lane.start.frame % 16, lane.start.countdown) :: t.starts
                      carried := t.carried + (if lane.start.rpm.val % 3 ≠ 0 then 1 else 0) }
      -- second game: on some frames a tilted car ignores the throttle
      let tilted := s.cell (0xCA + p) ≠ 0 && (s.cell 0x81 + 1) % 4 / 2 = 0
      let inp : Input := ⟨fires[p]! && !tilted, held[p]!⟩
      let cd := lane.start.countdownAt lane.k
      let r := lane.race.step (lane.start.frameAt lane.k) cd inp
      match frame c s with
      | .error e => throw (IO.userError e)
      | .ok (s', seen) =>
        t := { t with frames := t.frames + 1 }
        if lane.race.status = .racing then
          t := { t with steps := t.steps + 1, tiltSteps := t.tiltSteps + (if tilted then 1 else 0) }
          unless agrees s' p (cd = 0) r && (seen.finish == if r.status = .finished then some p else none) do
            IO.println s!"MISMATCH seed {seed} player {p} start {repr lane.start} step {lane.k} input {repr inp}"
            IO.println s!"  rules before {repr lane.race}\n  rules after {repr r}"
            IO.println s!"  ram rpm {s'.cell (0xA8+p)} cc {s'.cell (0xCC+p)} speed {s'.cell (0xC0+p)} pos {s'.cell (0xBA+p)} D2 {s'.cell (0xD2+p)} D4 {s'.cell (0xD4+p)} clock {timer s' p}"
            return 1
          if r.early && !lane.race.early then t := { t with early := t.early + 1 }
          match r.status with
          | .finished =>
            t := { t with finished := t.finished + 1, best := if r.early then t.best else min t.best r.clock }
          | .blown => t := { t with blown := t.blown + 1 }
          | .timedOut => t := { t with timedOut := t.timedOut + 1 }
          | .racing => pure ()
        lanes := lanes.set! p (some { lane with k := lane.k + 1, race := r })
        s := s'
  IO.println s!"seed {seed}: {races} races, {t.frames} frames, {t.steps} player steps compared, 0 mismatches; finished {t.finished}, early {t.early}, blown {t.blown}, timed out {t.timedOut}; {t.carried} starts with carried-over RPM not divisible by 3; {t.tiltSteps} tilted steps; {t.starts.length} different (phase, countdown) starts; fastest legal {t.best} ticks"
  return 0

/-- Play a list for player `p` (the other player does nothing) from a start with the wanted frame counter
just before player `p`'s first step (the step itself sees that plus one), and report the finish branch. -/
def replay (rom : ByteArray) (name : String) (moves : Nat → Input) (frameWanted p : Nat) : IO Unit := do
  let mut s := powerOn rom 0xA5
  for _ in [0:2000] do
    if s.cpu.pc ≠ 0xF016 then
      match step s.cpu s.mem with
      | some (c, m) => s := ⟨c, m⟩
      | none => throw (IO.userError "stuck")
  -- press Reset so that the next frame has old counter value `frameWanted` (even for player 0)
  let mut k := 0
  for _ in [0:700] do
    let ready := s.cell 0x81 % 16 = (frameWanted + 15) % 16
    match frame { reset := ready && k = 0 } s with
    | .ok (s', _) => s := s'; if ready && k = 0 then k := 1
    | .error e => throw (IO.userError e)
    if k = 1 then break
  let mut j := 0
  for _ in [0:700] do
    let q := s.cell 0x81 % 2
    let i := moves j
    let c : Ctl := if p = 0 then { fire0 := i.fire, sticks := if i.left then 0xBF else 0xFF }
      else { fire1 := i.fire, sticks := if i.left then 0xFB else 0xFF }
    match frame c s with
    | .ok (s', seen) =>
      if seen.finish = some p then
        IO.println s!"{name}, player {p}: branch $F39E taken in step {j}; clock {repr (timer s' p)} (x 0.0001 s), other player's clock {repr (timer s' (1 - p))}, $D4 = {s'.cell (0xD4 + p)} (0 = legal, 29 = EARLY, 1 = BLOWN)"
        return
      s := s'
    | .error e => throw (IO.userError e)
    if q = p then j := j + 1
  IO.println s!"{name}: no finish"

def main (args : List String) : IO UInt32 := do
  match args with
  | [f, "random", seed, races] => randomRaces (← IO.FS.readBinFile f) seed.toNat! races.toNat!
  | [f, "replay"] =>
    let rom ← IO.FS.readBinFile f
    for (fr, l) in [(0, best0), (2, best2), (4, best4), (6, best6), (8, best8), (10, best10), (12, best12), (14, best14)] do
      replay rom s!"best{fr}" (play l) fr 0
    replay rom "best0" (play best0) 15 1
    replay rom "falseStart" (play falseStart) 0 0
    replay rom "falseStart" (play falseStart) 15 1
    return 0
  | _ => IO.println "usage: lockstep ROM random SEED RACES | lockstep ROM replay"; return 2
