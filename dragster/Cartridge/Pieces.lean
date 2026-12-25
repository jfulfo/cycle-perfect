import Dragster.Machine.Seg
import Dragster.Rules
import Cartridge.Display

/-!
# The race logic of the cartridge, piece by piece

Each `..._ok` theorem is a kernel-checked symbolic run of the real program from one address to the next.
`p` is the player being served (0 or 1).  Cells are RAM addresses minus `$80`.
-/

namespace Dragster.Cartridge
open Dragster Sym Mos Atari

/-! Short names for expressions. -/
def cl (i : Nat) : E := .cell i
def lt (n : Nat) : E := .lit n
def yes (e : E) : E × Nat := (e, 1)
def no (e : E) : E × Nat := (e, 0)
def eqE (a b : E) : E := .un .isZero (.bi .cmpDiff a b)
def geE (a b : E) : E := .bi .cmpCarry a b
def zE (a : E) : E := .un .isZero a
def negE (a : E) : E := .un .bit7 a

/-- Set each of these cells to the number `n`. -/
def all (n : Nat) (l : List Nat) : List (Nat × E) := l.map fun i => (i, .lit n)

/-- Program point with Y known too. -/
def atY (pc p g : Nat) : SState := { at' pc p with y := some (.lit g) }

/-- Program point with X unknown. -/
def at0 (pc p : Nat) : SState := { at' pc p with x := none }

/-! ### Frame counter, switches, countdown -/

def incPosts (p : Nat) : List Post :=
  [{ at_ := at' 0xF2C8 p, sets := [(1, .un .inc (cl 1))], needs := [no (zE (.un .inc (cl 1)))] },
   { at_ := at' 0xF2C8 p, sets := [(1, .un .inc (cl 1)), (57, .un .inc (cl 57))]
     needs := [no (zE (.un .inc (cl 57)))] },
   { at_ := at' 0xF2C8 p, sets := [(1, .un .inc (cl 1)), (57, .bi .shr (.un .inc (cl 57)) (lt 1))]
     needs := [yes (zE (.un .inc (cl 57)))] }]

theorem inc_ok : ∀ p, p < 2 →
    segOK ntsc (memN [0xF2C8]) 500 keep { at' 0xF29A p with facts := parity p } (incPosts p) = true := by
  decide +kernel

/-- Reset is pressed (or a stick is pushed right while both engines are off), or not. -/
def switchPosts (p : Nat) : List Post := [{ at_ := at' 0xF2E9 p }, { at_ := at' 0xF2EE p }]

theorem switch_ok : ∀ p, p < 2 →
    segOK ntsc (memN [0xF2E9, 0xF2EE]) 500 keep (at' 0xF2C8 p) (switchPosts p) = true := by
  decide +kernel

/-- What Select does; `e` is the new game number and `e1` one more. -/
def selectSets (e e1 : E) : List (Nat × E) :=
  [(13, lt 0), (57, e), (76, e1), (77, lt 10), (84, lt 0)] ++ all 30 [82, 83] ++
  all 170 [51, 52, 53, 54] ++ all 4 [86, 87]

/-- What Reset does.  It leaves the engine speeds (cells 40, 41) alone. -/
def resetSets : List (Nat × E) :=
  [(13, lt 159)] ++ all 170 [51, 52, 53, 54] ++
  all 0 [57, 58, 59, 64, 65, 66, 67, 76, 77, 78, 79, 82, 83, 84, 85] ++ all 4 [86, 87]

def resetPosts (p : Nat) : List Post :=
  [{ at_ := at0 0xF016 p, sets := resetSets },
   { at_ := at0 0xF32E p
     sets := selectSets (.bi .and (cl 0) (lt 1)) (.un .inc (.bi .and (cl 0) (lt 1))) ++ all 0 [58, 59, 64, 65, 66, 67, 78, 79, 85] }]

theorem reset_ok : ∀ p, p < 2 →
    segOK ntsc (memN [0xF016, 0xF32E]) 3000 keep (at' 0xF2E9 p) (resetPosts p) = true := by
  decide +kernel

def countPosts (p : Nat) : List Post :=
  [{ at_ := at0 0xF32E p, needs := [yes (zE (cl 13))] },
   { at_ := at0 0xF32E p, sets := [(13, .un .dec (cl 13))]
     needs := [no (zE (cl 13)), no (zE (.un .dec (cl 13)))] },
   { at_ := at0 0xF32E p
     sets := (13, .un .dec (cl 13)) :: [51, 52, 53, 54, 55, 56].map fun i => (i, .bi .shr (cl 13) (lt 0))
     needs := [no (zE (cl 13)), yes (zE (.un .dec (cl 13)))] },
   { at_ := at0 0xF32E p, sets := selectSets (.bi .and (.un .inc (cl 0)) (lt 1)) (.un .inc (.bi .and (.un .inc (cl 0)) (lt 1))) }]

theorem count_ok : ∀ p, p < 2 →
    segOK ntsc (memN [0xF32E]) 3000 keep (at' 0xF2EE p) (countPosts p) = true := by
  decide +kernel

/-- Power-on: all RAM is cleared, whatever it was, and the program goes the way of Select. -/
def powerState : SState :=
  { a := none, x := none, y := none, sp := none, pc := 0xF000, c := none, z := none, d := none, n := none
    cells := [], facts := [] }

def powerPosts : List Post :=
  [{ at_ := at0 0xF32E 0
     sets := selectSets (lt 0) (lt 1) ++ all 0 [1, 40, 41, 55, 56, 58, 59, 64, 65, 66, 67, 78, 79, 85] }]

theorem power_ok : segOK ntsc (memN [0xF32E]) 3000 keep powerState powerPosts = true := by
  decide +kernel

/-! ### Clock -/

/-- Carry out of the two lower clock bytes when 0.0334 s is added. -/
def carry1 (p : Nat) : E := .tr .daddCarry (cl (55 + p)) (lt 0x34) (lt 0)
def carry2 (p : Nat) : E := .tr .daddCarry (cl (53 + p)) (lt 0x03) (carry1 p)
def carry3 (p : Nat) : E := .tr .daddCarry (cl (51 + p)) (lt 0x00) (carry2 p)

def clockPosts (p : Nat) : List Post :=
  [-- idle for a long time: the race is frozen
   { at_ := at' 0xF4A4 p, needs := [yes (negE (cl 57))] },
   -- this player has finished
   { at_ := at' 0xF4A4 p, sets := [(82 + p, lt 1), (40 + p, lt 0)], needs := [no (zE (cl (82 + p)))] },
   -- countdown
   { at_ := at' 0xF367 p, needs := [no (zE (cl 13)), yes (zE (cl (82 + p))), no (negE (cl 57))] },
   -- the clock ticks
   { at_ := at' 0xF367 p
     sets := [(55 + p, .tr .daddVal (cl (55 + p)) (lt 0x34) (lt 0)),
       (53 + p, .tr .daddVal (cl (53 + p)) (lt 0x03) (carry1 p)),
       (51 + p, .tr .daddVal (cl (51 + p)) (lt 0x00) (carry2 p))]
     needs := [no (carry3 p), yes (zE (cl 13)), yes (zE (cl (82 + p))), no (negE (cl 57))] },
   -- the clock overflows: 99.99
   { at_ := at' 0xF4A4 p
     sets := [(82 + p, lt 1), (40 + p, lt 0), (51 + p, lt 0x99), (53 + p, lt 0x99),
       (55 + p, .tr .daddVal (cl (55 + p)) (lt 0x34) (lt 0))]
     needs := [yes (carry3 p), yes (zE (cl 13)), yes (zE (cl (82 + p))), no (negE (cl 57))] }]

theorem clock_ok : ∀ p, p < 2 →
    segOK ntsc (memN [0xF367, 0xF4A4]) 500 keep (at0 0xF32E p) (clockPosts p) = true := by
  decide +kernel

/-! ### Position -/

def movePosts (p : Nat) : List Post :=
  [{ at_ := at' 0xF3A0 p, needs := [yes (zE (cl (64 + p)))] },
   { at_ := at' 0xF392 p
     sets := [(66 + p, .tr .addVal (cl (64 + p)) (cl (66 + p)) (lt 0)), (58 + p, .un .inc (cl (58 + p)))]
     needs := [yes (.tr .addCarry (cl (64 + p)) (cl (66 + p)) (lt 0)), no (zE (cl (64 + p)))] },
   { at_ := at' 0xF392 p
     sets := [(66 + p, .tr .addVal (cl (64 + p)) (cl (66 + p)) (lt 0))]
     needs := [no (.tr .addCarry (cl (64 + p)) (cl (66 + p)) (lt 0)), no (zE (cl (64 + p)))] }]

theorem move_ok : ∀ p, p < 2 →
    segOK ntsc (memN [0xF392, 0xF3A0]) 500 keep (at' 0xF367 p) (movePosts p) = true := by
  decide +kernel

/-- `$F39E` is the finish branch: the program gets there when the position is at least `$60`. -/
def linePosts (p : Nat) : List Post :=
  [{ at_ := at' 0xF39E p, z := some (eqE (cl (58 + p)) (lt 96)), needs := [yes (geE (cl (58 + p)) (lt 96))] },
   { at_ := at' 0xF3A0 p, needs := [no (geE (cl (58 + p)) (lt 96))] }]

theorem line_ok : ∀ p, p < 2 →
    segOK ntsc (memN [0xF39E, 0xF3A0]) 500 keep (at' 0xF392 p) (linePosts p) = true := by
  decide +kernel

/-- Zero flag set (position exactly `$60`): the race goes on. -/
theorem onLine_ok : ∀ p, p < 2 →
    segOK ntsc (memN [0xF3A0]) 500 keep { at' 0xF39E p with z := some (lt 1) } [{ at_ := at' 0xF3A0 p }] = true := by
  decide +kernel

/-- Zero flag clear: finished. -/
def crossedPosts (p : Nat) : List Post :=
  [{ at_ := at' 0xF4A4 p, sets := [(82 + p, lt 1), (40 + p, lt 0)] }]

theorem crossed_ok : ∀ p, p < 2 →
    segOK ntsc (memN [0xF4A4]) 500 keep { at' 0xF39E p with z := some (lt 0) } (crossedPosts p) = true := by
  decide +kernel

/-! ### Engine -/

/-- The gear cell holds the gear, plus 128 while the clutch is in. -/
def gearCells : List Nat := [0, 1, 2, 3, 4, 128, 129, 130, 131, 132]
def effGear (cc : Nat) : Nat := bif Nat.ble 128 cc then 0 else cc

def maskZero (g : Nat) : Facts :=
  if rpmMask g = 0 then [] else [yes (zE (.bi .and (cl 1) (lt (rpmMask g))))]

def throttlePosts (p cc : Nat) : List Post :=
  let g := effGear cc
  [{ at_ := at' 0xF43B p, sets := [(76 + p, lt cc)], needs := [no (zE (cl (78 + p)))] },
   { at_ := atY 0xF401 p g, sets := [(76 + p, lt cc)]
     needs := [no (zE (.bi .and (cl 1) (lt (rpmMask g))))] },
   { at_ := atY 0xF3E3 p g
     sets := [(76 + p, lt cc), (40 + p, .tr .addVal (cl (40 + p)) (lt (rpmStep g)) (lt 0)), (57, lt 12)]
     needs := maskZero g },
   { at_ := atY 0xF3E3 p g
     sets := [(76 + p, lt cc), (40 + p, .tr .subVal (cl (40 + p)) (lt (rpmStep g)) (lt 1))]
     needs := maskZero g }]

theorem throttle_ok : ∀ p, p < 2 → ∀ cc, cc ∈ gearCells →
    segOK ntsc (memN [0xF3E3, 0xF401, 0xF43B]) 500 keep
      { at' 0xF3A0 p with cells := [(15, some (lt p)), (76 + p, some (lt cc))] } (throttlePosts p cc) = true := by
  decide +kernel

def blowPosts (p g : Nat) : List Post :=
  [{ at_ := atY 0xF401 p g, sets := [(40 + p, lt 0)], needs := [yes (negE (cl (40 + p)))] },
   { at_ := atY 0xF401 p g, sets := [(40 + p, lt 0), (84 + p, lt 1), (78 + p, lt 26)]
     needs := [yes (geE (cl (40 + p)) (lt 32)), no (negE (cl (40 + p)))] },
   { at_ := atY 0xF401 p g, needs := [no (geE (cl (40 + p)) (lt 32)), no (negE (cl (40 + p)))] }]

theorem blow_ok : ∀ p, p < 2 → ∀ g, g < 5 →
    segOK ntsc (memN [0xF401]) 500 keep (atY 0xF3E3 p g) (blowPosts p g) = true := by
  decide +kernel

/-! ### Speed -/

/-- The speed limit as the program computes it: `n` rotations of `a` with carry `c`. -/
def rotE : Nat → E → E → E
  | 0, a, _ => a
  | n + 1, a, c => rotE n (.bi .shl a c) (.un .bit7 a)

def limitE (p g : Nat) : E := rotE (g - 1) (cl (40 + p)) (geE (cl (40 + p)) (lt 20))

def pullPosts (p : Nat) : Nat → List Post
  | 0 => [{ at_ := at' 0xF43B p }]
  | g + 1 =>
    let l := limitE p (g + 1)
    let v := cl (64 + p)
    let far := geE (.tr .subVal l v (lt 1)) (lt 16)
    let up := (64 + p, .un .inc (.un .inc v))
    [{ at_ := at' 0xF43B p, needs := [yes (eqE l v)] },
     { at_ := at' 0xF43B p, sets := [up], needs := [no far, yes (geE l v), no (eqE l v)] },
     { at_ := at' 0xF43B p, sets := [up], needs := [no (zE (cl (78 + p))), yes far, yes (geE l v), no (eqE l v)] },
     { at_ := at' 0xF43B p, sets := [up, (40 + p, .un .dec (cl (40 + p)))]
       needs := [yes (zE (cl (78 + p))), yes far, yes (geE l v), no (eqE l v)] },
     { at_ := at' 0xF43B p, needs := [yes (zE v), no (geE l v), no (eqE l v)] },
     { at_ := at' 0xF43B p, sets := [(64 + p, .un .dec v)], needs := [no (zE v), no (geE l v), no (eqE l v)] }]

theorem pull_ok : ∀ p, p < 2 → ∀ g, g < 5 →
    segOK ntsc (memN [0xF43B]) 500 keep (atY 0xF401 p g) (pullPosts p g) = true := by
  decide +kernel

/-! ### Clutch and gears -/

/-- Bit 2 of the stick cell: 0 while the stick is held left. -/
def stickE (p : Nat) : E := .bi .and (cl (45 + p)) (lt 4)
/-- Clutch in: set the top bit of the gear cell. -/
def clutchE (p : Nat) : E := .bi .shr (.bi .shl (cl (76 + p)) (lt 0)) (lt 1)
/-- One gear up, clutch out. -/
def upE (p : Nat) : E := .bi .and (.un .inc (cl (76 + p))) (lt 127)

def shiftPosts (p : Nat) : List Post :=
  let s := stickE p
  let moved := no (eqE s (cl (86 + p)))
  let stick := (86 + p, s)
  [{ at_ := at' 0xF466 p, sets := [stick], needs := [yes (eqE s (cl (86 + p)))] },
   -- pressed
   { at_ := at' 0xF466 p, sets := [stick, (76 + p, clutchE p)], needs := [yes (eqE s (lt 0)), moved] },
   -- cannot happen: the top bit was just set
   { at_ := at' 0xF466 p, any := [86 + p, 76 + p, 84 + p], needs := [no (.un .bit7 (clutchE p))] },
   -- released during the countdown: EARLY
   { at_ := at' 0xF466 p, sets := [stick, (84 + p, lt 29), (76 + p, lt 4)]
     needs := [yes (geE (upE p) (lt 4)), no (zE (cl 13)), no (eqE s (lt 0)), moved] },
   { at_ := at' 0xF466 p, sets := [stick, (84 + p, lt 29), (76 + p, upE p)]
     needs := [no (geE (upE p) (lt 4)), no (zE (cl 13)), no (eqE s (lt 0)), moved] },
   -- released
   { at_ := at' 0xF466 p, sets := [stick, (76 + p, lt 4)]
     needs := [yes (geE (upE p) (lt 4)), yes (zE (cl 13)), no (eqE s (lt 0)), moved] },
   { at_ := at' 0xF466 p, sets := [stick, (76 + p, upE p)]
     needs := [no (geE (upE p) (lt 4)), yes (zE (cl 13)), no (eqE s (lt 0)), moved] }]

theorem shift_ok : ∀ p, p < 2 →
    segOK ntsc (memN [0xF466]) 500 keep (at' 0xF43B p) (shiftPosts p) = true := by
  decide +kernel

end Dragster.Cartridge
