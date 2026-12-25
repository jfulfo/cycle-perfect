import Dragster.Rules

/-!
# A checker for finite certificates

A certificate lists, for every timed step, the cars that could still make it, each with the largest
distance it can have.  This file only *defines* the checker.  `Dragster.Soundness` proves that a
certificate accepted by it really bounds every possible run.

The data are packed into big natural numbers because the Lean kernel computes quickly on those.
Entry layout (73 bits): rpm 5, gear 3, clutch 1, held 1, speed 8, distance 15, then for each of the
four inputs a 10-bit index of the entry in the next layer that covers the successor
(1023 = the engine blows, or the successor can no longer finish in time).
-/

namespace Dragster

/-- `finishPosition < d / 256` says exactly `24832 ≤ d`. -/
def finishDist : Nat := 24832

/-- The most distance that can still be covered in `m` steps when the current speed is `v`:
speed rises by at most 2 per step and never passes 255. -/
def reach : Nat → Nat → Nat
  | _, 0 => 0
  | v, m + 1 => v + reach (min (v + 2) 255) m

/-- Closed form of `reach` (see `reach_le_reachFast`), quicker to evaluate. -/
def reachFast (v m : Nat) : Nat :=
  if v + 2 * m ≤ 257 then m * (v + m - 1) else
    let q := (256 - v) / 2
    q * (v + q - 1) + (m - q) * 255

def entryAt (layer i : Nat) : Nat := layer >>> (73 * i) % 0x2000000000000000000

def carOf (e : Nat) : Car :=
  { rpm := e % 32, gear := e / 32 % 8, clutch := Nat.beq (e / 256 % 2) 1
    held := Nat.beq (e / 512 % 2) 1, speed := e / 1024 % 256 }

def distOf (e : Nat) : Nat := e / 262144 % 32768

def sameCar (a b : Car) : Bool :=
  Nat.beq a.rpm b.rpm && Nat.beq a.gear b.gear && Nat.beq a.speed b.speed &&
    (a.clutch == b.clutch) && (a.held == b.held)

/-- Check one successor: `m` more steps remain after it, its distance is `d`. -/
def checkMove (m nextN next d idx : Nat) : Option Car → Bool
  | none => true
  | some c =>
    bif Nat.beq idx 1023 then Nat.blt (d + reachFast c.speed m) finishDist
    else
      Nat.blt idx nextN && sameCar (carOf (entryAt next idx)) c &&
        Nat.ble d (distOf (entryAt next idx))

/-- Check one entry: it does not finish in this step, and all four successors are accounted for. -/
def checkEntry (frame m nextN next e : Nat) : Bool :=
  let c := carOf e
  let d := distOf e + c.speed
  Nat.blt d finishDist &&
    checkMove m nextN next d (e / 0x200000000 % 1024) (c.next frame ⟨false, false⟩) &&
    checkMove m nextN next d (e / 0x80000000000 % 1024) (c.next frame ⟨false, true⟩) &&
    checkMove m nextN next d (e / 0x20000000000000 % 1024) (c.next frame ⟨true, false⟩) &&
    checkMove m nextN next d (e / 0x8000000000000000 % 1024) (c.next frame ⟨true, true⟩)

def checkEntries (frame m nextN next : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, layer =>
    checkEntry frame m nextN next (layer % 0x2000000000000000000) &&
      checkEntries frame m nextN next n (layer / 0x2000000000000000000)

/-- Does the layer have an entry for car `c` (with any distance)? -/
def hasCar (c : Car) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, layer => sameCar (carOf (layer % 0x2000000000000000000)) c ||
      hasCar c n (layer / 0x2000000000000000000)

/-- The cars possible when the clock starts: neutral, standing, any RPM below 32. -/
def startCars : List Car :=
  (List.range 32).flatMap fun r => [false, true].map fun h => ⟨r, 0, h, h, 0⟩

/-- All starting cars are listed in the layer. -/
def hasStartCars (n layer : Nat) : Bool := startCars.all (hasCar · n layer)

end Dragster
