/-!
# The written rules of Atari 2600 Dragster (one player's lane, first game)

These are the *written* rules: a transcription of `docs/FINDINGS.md` and `dragster/model.py` from the
MIT-licensed project `c0ntracode/dragster-breakdown`.  Nothing in this file mentions the cartridge.
Whether the cartridge obeys these rules is a separate question (see `README.md`).

Two things were added to that project's rules after reading the program: Reset does not clear the
engine speed, so a race may start with any RPM from 0 to 31, and the race ends when the clock overflows.

The game serves the two players in turn, one per frame.  One *step* is one frame of our player (30 per
second).  In each step the game does, in this order:
clock, position, engine speed (RPM), car speed, gear shift.
-/

namespace Dragster

/-- What the player is doing during one step: the fire button (throttle) and stick-left (clutch). -/
structure Input where
  fire : Bool
  left : Bool
deriving DecidableEq, Repr

/-- Everything about the car except how far it has gone. -/
structure Car where
  /-- engine speed; reaching 32 blows the engine -/
  rpm : Nat
  /-- 0 (neutral) to 4 -/
  gear : Nat
  /-- the clutch is in: the car behaves as in neutral -/
  clutch : Bool
  /-- stick-left was held in the previous step -/
  held : Bool
  /-- car speed, in distance units per step -/
  speed : Nat
deriving DecidableEq, Repr

/-- RPM only changes in steps where `frame &&& rpmMask gear = 0`. -/
def rpmMask : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | 3 => 6
  | _ => 14

/-- How much RPM changes at a time: 3 in neutral, 1 in gear. -/
def rpmStep : Nat → Nat
  | 0 => 3
  | _ => 1

/-- RPM after the throttle has been applied, in effective gear `g`. -/
def throttle (frame g : Nat) (fire : Bool) (rpm : Nat) : Nat :=
  if frame &&& rpmMask g = 0 then
    (if fire then rpm + rpmStep g else rpm - rpmStep g)
  else rpm

/-- Rotate the 8-bit value `a` left `n` times through the carry `c`, as the 6502 `ROL` does. -/
def rotateLeft : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | n + 1, a, c => rotateLeft n ((2 * a + c) % 256) ((2 * a + c) / 256)

/-- The speed the engine is pulling towards: RPM doubled once per gear above first. -/
def speedLimit (rpm gear : Nat) : Nat :=
  rotateLeft (gear - 1) rpm (if 20 ≤ rpm then 1 else 0)

/-- One step of the car.  `none` means the engine blew. -/
def Car.next (frame : Nat) (i : Input) (c : Car) : Option Car :=
  let g := if c.clutch then 0 else c.gear
  let rpm := throttle frame g i.fire c.rpm
  if 32 ≤ rpm then none else
  let limit := speedLimit rpm g
  -- the engine bogs down when it is far ahead of the wheels
  let rpm' := if g ≠ 0 ∧ c.speed + 16 ≤ limit then rpm - 1 else rpm
  let speed' :=
    if g = 0 then c.speed
    else if c.speed < limit then c.speed + 2
    else if limit < c.speed then c.speed - 1
    else c.speed
  -- pressing stick-left puts the clutch in; releasing it shifts up and lets the clutch out
  let released := c.held && !i.left
  let gear' := if released then min (c.gear + 1) 4 else c.gear
  let clutch' := if released then false else if i.left && !c.held then true else c.clutch
  some { rpm := rpm', gear := gear', clutch := clutch', held := i.left, speed := speed' }

inductive Status where
  | racing
  | finished
  | blown
  /-- the clock ran past 99.99 and the game ended the race -/
  | timedOut
deriving DecidableEq, Repr

/-- The whole race. -/
structure Race where
  car : Car
  /-- position * 256 + fraction -/
  dist : Nat
  /-- number of timed steps so far, that is, how often the clock has ticked -/
  clock : Nat
  /-- the game has marked this run EARLY (a gear shift before the countdown ended) -/
  early : Bool
  status : Status
deriving DecidableEq, Repr

/-- When Reset was pressed, as far as the rules can tell. -/
structure Start where
  /-- the 8-bit frame counter as the player's first step sees it (odd for player 0, even for player 1;
  the lowest bit never matters) -/
  frame : Nat
  /-- the start countdown after the player's first step (157 or 158 in the real game) -/
  countdown : Nat
  /-- the engine speed left over from before Reset: Reset does not clear it.  0 after power-on -/
  rpm : Fin 32
deriving DecidableEq, Repr

/-- The start countdown seen by step `k`.  It drops by 1 per frame, so by 2 per step. -/
def Start.countdownAt (s : Start) (k : Nat) : Nat := s.countdown - 2 * k

/-- The (8-bit) frame counter seen by step `k`. -/
def Start.frameAt (s : Start) (k : Nat) : Nat := (s.frame + 2 * k) % 256

/-- The race is over when the position (`dist / 256`) is greater than this. -/
def finishPosition : Nat := 0x60

/-- The clock counts in units of 0.0001 s; each tick adds this much. -/
def tick : Nat := 334

/-- The clock has six decimal digits.  When it overflows, the game shows 99.99 and ends the race. -/
def clockLimit : Nat := 1000000

/-- The state just after Reset: neutral, standing still, engine speed as it was. -/
def Race.initial (rpm : Fin 32) : Race :=
  { car := { rpm := rpm, gear := 0, clutch := false, held := false, speed := 0 }
    dist := 0, clock := 0, early := false, status := .racing }

/-- One step of the race, given the frame counter and the start countdown. -/
def Race.step (frame countdown : Nat) (i : Input) (r : Race) : Race :=
  if r.status ≠ .racing then r else
  let clock := if countdown = 0 then r.clock + 1 else r.clock
  if clockLimit ≤ clock * tick then { r with clock := clock, status := .timedOut } else
  let dist := r.dist + r.car.speed
  if r.car.speed ≠ 0 ∧ finishPosition < dist / 256 then
    { r with dist := dist, clock := clock, status := .finished }
  else match r.car.next frame i with
    | none => { r with dist := dist, clock := clock, status := .blown }
    | some car =>
      { car := car, dist := dist, clock := clock, status := .racing
        early := r.early || (r.car.held && !i.left && countdown ≠ 0) }

/-- The race after `n` steps, when the player does `inputs k` in step `k`. -/
def run (s : Start) (inputs : Nat → Input) : Nat → Race
  | 0 => Race.initial s.rpm
  | k + 1 => (run s inputs k).step (s.frameAt k) (s.countdownAt k) (inputs k)

/-- The run is over the line at step `n`, and was never EARLY or BLOWN up to then. -/
def LegalFinish (s : Start) (inputs : Nat → Input) (n : Nat) : Prop :=
  (run s inputs n).status = .finished ∧
  ∀ k, k ≤ n → (run s inputs k).early = false ∧ (run s inputs k).status ≠ .blown

/-- Each timed step adds 0.0334 s.  The display cuts off after hundredths of a second. -/
def displayedHundredths (timedSteps : Nat) : Nat := timedSteps * tick / 100

end Dragster
