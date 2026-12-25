/-!
# Barnstorming, game mode 1: the rules, frame by frame

This is a Lean port of `tools/tables/model.h`.  All quantities are natural numbers holding the same values as the
cartridge's own variables (the RAM address is given in brackets).  Everything that comes from the cartridge's
tables or from its pictures is a parameter, collected in `World`; no such data is written down here.

Heights grow downwards: 20 is the top of the sky, 125 the ground.
-/

namespace Barn

/-- What the player can do in one frame, as the game sees it. -/
structure Input where
  up : Bool := false
  down : Bool := false
  button : Bool := false
  /-- left difficulty switch in position A -/
  leftA : Bool := false
  /-- right difficulty switch in position A -/
  rightA : Bool := false
  reset : Bool := false
  /-- any other stick direction (left, right, second joystick); it only counts as a sign of life -/
  other : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- Tables and pictures of the cartridge. -/
structure World where
  /-- the map: 0 nothing, odd windmill, 2 barn -/
  kind : Nat → Nat
  /-- does the plane touch the windmill? height, x, propeller phase, windmill phase -/
  mill : Nat → Nat → Nat → Nat → Bool
  /-- does the plane touch the barn? height, wide x, propeller phase -/
  barn : Nat → Nat → Nat → Bool
  /-- does the plane touch the goose of a lane? lane, height, x, second copy shown, goose phase, propeller phase -/
  goose : Nat → Nat → Nat → Bool → Nat → Nat → Bool
  gooseLimit : Nat → Nat
  gooseNext : Nat → Nat
  gooseType : Nat → Nat
  gooseBit : Nat → Nat
  gooseLaunch : Nat → Nat
  gooseAnim : Nat → Nat

/-- One lane of geese. -/
structure Lane where
  x : Nat := 0      -- [E8+k]
  copy : Nat := 0   -- [E0+k], low half
  num : Nat := 1    -- [C2+k]
  typ : Nat := 0    -- [C5+k]
  anim : Nat := 0   -- [ED+k]
  hit : Bool := false  -- [B1+k]
  tmr : Nat := 0    -- [AC+k]
deriving DecidableEq, Repr, Inhabited

structure State where
  f : Nat            -- [81] frame counter
  on : Bool          -- [CF] play has started
  over : Bool        -- [D1] no game may start: only Reset clears this
  fin : Bool         -- [B0] the last barn has been counted
  time : Nat         -- [B5-B8] frames on the game's clock (kept there as minutes, seconds, hundredths)
  quiet : Nat        -- [A8] full turns of the frame counter without any input
  y : Nat            -- [8F] height
  vy : Nat           -- [D5]
  vx : Nat           -- [D6]
  dx : Nat           -- [D8] last move, 255 = one pixel backwards
  dy : Nat           -- [D7]
  fx : Nat           -- [DA] sixteenths left over
  fy : Nat           -- [D9]
  x0 : Nat           -- [E8] x of a narrow object
  xb : Nat           -- [DF] x of a barn
  wide : Bool        -- [F3] the present object is a barn
  idx : Nat          -- [A4] number of the present object
  hit : Bool         -- [B1] building touched in the last picture
  tmr : Nat          -- [AC] frames of knock left
  kst : Nat          -- [AA] kind of knock
  fall : Nat         -- [AB]
  cd : Nat           -- [D2] cooldown after a barn
  left : Nat         -- [D3] barns to go (a plain number here, decimal digits in the game)
  gf : Nat           -- [D0] geese flying
  gi : Nat           -- [A5]
  g1 : Lane
  g2 : Lane
  g3 : Lane
  dc : Nat           -- [DC]
  f1 : Nat           -- [F1]
  f2 : Nat           -- [F2]
  pa : Nat           -- [90] propeller phase
  wa : Nat           -- [91] windmill phase
deriving DecidableEq, Repr, Inhabited

/-! ### The logic, in the order in which the game does it -/

/-- Forward speed: only changes on even frames. -/
def speedX (f vx : Nat) (button : Bool) : Nat :=
  if f % 2 = 1 then vx
  else if button then (if vx < 37 then vx + 1 else 37)
  else if vx < 24 then vx + 1 else if 24 < vx then vx - 1 else vx

/-- Climbing speed: builds up on even frames while up or down is held. -/
def speedY (f vy : Nat) (held : Bool) : Nat :=
  if f % 2 = 1 then vy else if held then min 23 (vy + 5) else 0

/-- One lane of geese moves by the plane's last move plus one.  Returns the lane and whether it stops flying. -/
def moveLane (W : World) (dx : Nat) (g : Lane) : Lane × Bool :=
  let p := if g.x = 0 then 160 else g.x
  let n := (p + 256 - (dx + 255) % 256) % 256
  if n ≠ 0 ∧ n < 161 then
    ({ g with x := n, copy := if n < W.gooseLimit g.typ then g.typ else 0 }, false)
  else if g.copy ≠ 0 then ({ g with x := W.gooseNext g.copy, copy := 0, typ := 0 }, false)
  else ({ g with num := (g.num + 1) % 4, typ := W.gooseType ((g.num + 1) % 4), x := 0 }, true)

/-- The three lanes, third lane first; its flag is bit 0. -/
def moveGeese (W : World) (s : State) : State :=
  let r3 := if s.gf % 2 = 1 then moveLane W s.dx s.g3 else (s.g3, false)
  let r2 := if s.gf / 2 % 2 = 1 then moveLane W s.dx s.g2 else (s.g2, false)
  let r1 := if s.gf / 4 % 2 = 1 then moveLane W s.dx s.g1 else (s.g1, false)
  let gf := if r3.2 then s.gf ^^^ W.gooseBit 3 else s.gf
  let gf := if r2.2 then gf ^^^ W.gooseBit 2 else gf
  let gf := if r1.2 then gf ^^^ W.gooseBit 1 else gf
  { s with g1 := { r1.1 with anim := s.f1 }, g2 := { r2.1 with anim := s.f1 },
           g3 := { r3.1 with anim := s.f1 }, gf := gf }

/-- Propeller and windmill. -/
def animate (s : State) (button : Bool) : State :=
  let pa := if s.f % 2 = 0 ∧ (button ∨ s.f % 4 = 0) then s.pa + 1 else s.pa
  let wa := if s.f % 4 = 0 then s.wa + 1 else s.wa
  { s with pa := if 3 ≤ pa then 0 else pa, wa := if 3 ≤ wa then 0 else wa }

/-- Height limit of a barn: with the left switch in A one has to fly lower. -/
def barnLimit (leftA : Bool) : Nat := if leftA then 121 else 100

/-- Does this frame start a knock?  Only looked at while no knock is in progress. -/
def newKnock (W : World) (s : State) (leftA : Bool) : Bool :=
  s.hit && (W.kind s.idx % 2 == 1 || (decide (12 ≤ s.xb) && decide (s.y < barnLimit leftA)))

/-- A touch that is no knock counts a barn, if the cooldown is over and the plane is still in front. -/
def touchBarn (s : State) : State :=
  if s.cd = 0 then
    if 48 ≤ s.xb ∧ s.left ≠ 0 then { s with cd := 80, left := s.left - 1, fin := s.fin || s.left == 1 }
    else { s with cd := 80 }
  else s

/-- Height during a knock. -/
def knockY (kst f y : Nat) : Nat :=
  if 128 ≤ kst then y
  else if kst = 1 then
    if f % 2 = 1 then y + 5 else let z := (y + 255) % 256; if z < 100 then z + 2 else z
  else if f % 2 = 1 then y + 4 else (y + 251) % 256

/-- Kind of a knock: 2 backwards, 0 and 1 forwards. -/
def knockKind (W : World) (s : State) : Nat :=
  if 128 ≤ s.kst then
    if W.kind s.idx % 2 = 1 then (if s.x0 < 32 then 0 else 2)
    else if 57 ≤ s.xb then 2 else if s.y < 90 then 0 else 1
  else s.kst

/-- One frame of being knocked. -/
def knocked (W : World) (s : State) : State :=
  let k := knockKind W { s with y := knockY s.kst s.f s.y }
  { s with hit := false, y := knockY s.kst s.f s.y, kst := k,
           vx := if k = 2 then 0 else 4, dx := if k = 2 then 255 else 1 }

/-- Contact with buildings. -/
def buildings (W : World) (s : State) (leftA : Bool) : State :=
  if s.tmr ≠ 0 then knocked W { s with tmr := s.tmr - 1 }
  else
    let s := { s with kst := 255 }
    if newKnock W s leftA then knocked W { s with fall := 70, tmr := 35 }
    else if s.hit then touchBarn s else s

/-- One lane: a goose that was hit is carried along for 48 frames.  Second result: the plane was hit just now. -/
def gooseHit (f2 : Nat) (g : Lane) : Lane × Bool :=
  if g.tmr ≠ 0 then
    if g.x ≠ 0 then ({ g with tmr := g.tmr - 1, x := g.x + 2, anim := f2, hit := false }, false)
    else ({ g with tmr := g.tmr - 1 }, false)
  else if g.hit then ({ g with tmr := 48 }, true) else (g, false)

def geeseHits (s : State) : State :=
  let r1 := gooseHit s.f2 s.g1
  let r2 := gooseHit s.f2 s.g2
  let r3 := gooseHit s.f2 s.g3
  { s with g1 := r1.1, g2 := r2.1, g3 := r3.1, vx := if r1.2 || r2.2 || r3.2 then 16 else s.vx }

/-- Sixteenths of a pixel gained in this frame: the stick costs a sixteenth of the speed. -/
def gain (vx : Nat) (held : Bool) : Nat := if held then vx - vx / 16 else vx

def moveX (s : State) (held : Bool) : State :=
  if s.tmr ≠ 0 then s
  else { s with dx := (gain s.vx held + s.fx) / 16, fx := (gain s.vx held + s.fx) % 16 }

/-- Vertical movement; both directions together cancel out. -/
def moveY (s : State) (up down : Bool) : State :=
  let dy := (s.vy + s.fy) / 16
  let s := { s with dy := dy, fy := (s.vy + s.fy) % 16 }
  if s.fin then s
  else
    let y := if down then s.y + dy else s.y
    let y := if up then (y + 256 - dy) % 256 else y
    { s with y := min 125 (max 20 y) }

/-- The next object comes in when the present one is moved past the left edge. -/
def spawn (W : World) (s : State) : State :=
  let i := (s.idx + 1) % 64
  let s := { s with idx := i, hit := false }
  if W.kind i = 0 ∨ W.kind i % 2 = 1 then { s with wide := false, x0 := 159 }
  else { s with wide := true, xb := 183 }

/-- x of the narrow copy that goes with a barn. -/
def narrowX (xb : Nat) : Nat :=
  let n := (xb + 232) % 256
  if 224 ≤ n then n - 96 else n

/-- Objects move against the plane.  Landing exactly on 0 does not bring in the next one. -/
def scroll (W : World) (s : State) : State :=
  let x := if s.wide then s.xb else s.x0
  let n := (x + 256 - s.dx) % 256
  let s := if 240 ≤ n then spawn W { s with xb := if s.wide then 0 else s.xb, x0 := 0 }
           else if s.wide then { s with xb := n } else { s with x0 := n }
  if s.wide then { s with x0 := narrowX s.xb } else s

/-- Geese are only launched at speed 32 or more. -/
def launch (W : World) (s : State) (rightA : Bool) : State :=
  if 32 ≤ s.vx then
    let gi := (if s.f % (if rightA then 32 else 64) = 0 then s.gi + 1 else s.gi) % 16
    { s with gi := gi, gf := s.gf ||| W.gooseLaunch gi }
  else s

/-- After this many frames the game's clock shows 5 minutes (one frame is 1 + 171/256 hundredths) and play ends. -/
def timeLimit : Nat := 17986

/-- One frame of play before the picture is drawn. -/
def play (W : World) (s : State) (i : Input) : State :=
  let up := i.up || s.tmr ≠ 0
  let down := i.down || s.tmr ≠ 0
  let held := up || down
  let s := if s.fin then s else if timeLimit ≤ s.time then { s with over := true }
    else { s with time := s.time + 1, vx := speedX s.f s.vx i.button, vy := speedY s.f s.vy held }
  let s := moveGeese W s
  let s := if s.over then s else animate s i.button
  let s := { s with fall := s.fall - 1, cd := s.cd - 1 }
  let s := geeseHits (buildings W s i.leftA)
  launch W (scroll W (moveY (moveX s held) up down)) i.rightA

/-- The picture: it only matters through the contacts it finds, and through some counters. -/
def contact (W : World) (s : State) : Bool :=
  if s.wide then decide (s.xb < 184) && W.barn s.y s.xb s.pa
  else decide (s.x0 < 160) && s.idx ≠ 0 && W.kind s.idx == 3 && W.mill s.y s.x0 s.pa s.wa

def drawLane (W : World) (k y pa : Nat) (g : Lane) : Lane :=
  { g with hit := g.hit || W.goose k y g.x (g.copy ≠ 0) (g.anim / 16) pa }

def draw (W : World) (s : State) : State :=
  let s := { s with hit := s.hit || contact W s, g1 := drawLane W 1 s.y s.pa s.g1,
                    g2 := drawLane W 2 s.y s.pa s.g2, g3 := drawLane W 3 s.y s.pa s.g3 }
  let s := if s.f % 8 = 0 then { s with dc := (s.dc + 1) % 8, f1 := W.gooseAnim ((s.dc + 1) % 8) } else s
  { s with f2 := if s.f % 2 = 1 then 0 else 32,
           y := if s.fall = 0 ∧ s.vx < 10 ∧ s.y < 125 then s.y + 1 else s.y,
           f := (s.f + 1) % 256,
           quiet := if s.f = 255 then (if s.quiet = 255 then 128 else s.quiet + 1) else s.quiet }

/-- The state in which the console wakes up: nothing happens before Reset. -/
def powerOn : State where
  f := 1
  on := false
  over := true
  fin := false
  time := 0
  quiet := 0
  y := 125
  vy := 0
  vx := 0
  dx := 0
  dy := 0
  fx := 0
  fy := 0
  x0 := 0
  xb := 0
  wide := false
  idx := 0
  hit := false
  tmr := 0
  kst := 0
  fall := 0
  cd := 0
  left := 0
  gf := 0
  gi := 0
  g1 := {}
  g2 := {}
  g3 := {}
  dc := 1
  f1 := 16
  f2 := 32
  pa := 0
  wa := 0

/-- Reset: everything but the frame counter and the two animation phases starts afresh. -/
def resetState (s : State) : State :=
  { powerOn with over := false, left := 10, f := s.f, pa := s.pa, wa := s.wa, dc := 0, f1 := 0, f2 := 0 }

/-- Any key sets the idle counter back (and so does a knock, because the game then reads its own stick value). -/
def wake (s : State) (i : Input) : State :=
  if i.up || i.down || i.button || i.other || s.tmr ≠ 0 then { s with quiet := 0 } else s

/-- One whole frame.  After 128 turns of the frame counter without input the game stands still until a key is pressed.
The rules are only meant to be exact up to the end of a game (the landing after it is left out). -/
def frame (W : World) (s : State) (i : Input) : State :=
  if i.reset then draw W (resetState s)
  else
    let s := wake s i
    if 128 ≤ s.quiet ∨ s.over then draw W s
    else if s.on then draw W (play W s i)
    else if i.button then draw W (play W { s with on := true, f := 1 } i)
    else draw W s

/-! ### Movies

A movie is a list of frames of key states.  The difficulty switches are toggles: a switch changes when its key goes
from released to pressed (this is how BizHawk stores them).  After the last frame of the movie no key is pressed and
the switches stay where they are. -/

structure Keys where
  reset : Bool := false
  togLeft : Bool := false
  togRight : Bool := false
  up : Bool := false
  down : Bool := false
  button : Bool := false
  other : Bool := false
deriving DecidableEq, Repr, Inhabited

abbrev Movie := List Keys

/-- Keys in frame `n`, counted from 0; nothing after the end. -/
def Movie.keys (m : Movie) (n : Nat) : Keys := m.getD n {}

/-- Has a toggle that goes with `key` been moved to A by the time frame `n` is read? -/
def switchA (key : Nat → Bool) : Nat → Bool
  | 0 => key 0
  | n + 1 => switchA key n ^^ (key (n + 1) && !key n)

def Movie.input (m : Movie) (n : Nat) : Input :=
  let k := m.keys n
  { up := k.up, down := k.down, button := k.button, reset := k.reset, other := k.other,
    leftA := switchA (fun j => (m.keys j).togLeft) n, rightA := switchA (fun j => (m.keys j).togRight) n }

/-- The state after `n` frames, from any stream of inputs. -/
def run (W : World) (inp : Nat → Input) : Nat → State
  | 0 => powerOn
  | n + 1 => frame W (run W inp n) (inp n)

/-- The tenth barn has been counted and the game is over. -/
def Finished (s : State) : Prop := s.on = true ∧ s.fin = true

instance (s : State) : Decidable (Finished s) := inferInstanceAs (Decidable (_ ∧ _))

/-- The game is finished in movie frame `n` (counted from 0) for the first time. -/
def FinishesAt (W : World) (inp : Nat → Input) (n : Nat) : Prop :=
  Finished (run W inp (n + 1)) ∧ ∀ k, k < n + 1 → ¬ Finished (run W inp k)

end Barn
