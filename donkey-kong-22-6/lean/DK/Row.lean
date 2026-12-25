import DK.LinkJR
import DK.Timer
/-!
# One play frame as a finite calculation

A *row* is a packed number `N`: what is known about the cells that belong to Jumpman, the rivets and the hammers (16 bits for a cell: 0 if nothing is
known, otherwise 256 + value).  `frame q N` runs one play frame through the exact trees of J, J1 and R from what a row knows, and gives every outcome to
the check `q`.  All of this is evaluated by the kernel; DK/Move.lean proves what it means for the machine.
-/
namespace DK.Row
open DK.Ex

/-- the cells that are followed: those of `moveCell`, then those that the pieces must leave alone (lives, timer, hit record) -/
def moveL : List Nat := [0x6200, 0x6203, 0x6204, 0x6205, 0x6206, 0x620C, 0x620E, 0x620F, 0x6210, 0x6211, 0x6212, 0x6213, 0x6214, 0x6215, 0x6216, 0x6217, 0x6218,
  0x621A, 0x621B, 0x621C, 0x621E, 0x621F, 0x6220, 0x6221, 0x6222, 0x6290, 0x6291, 0x6292, 0x6293, 0x6294, 0x6295, 0x6296, 0x6297, 0x6298, 0x6299,
  0x6680, 0x6681, 0x6683, 0x6685, 0x6689, 0x668A, 0x6690, 0x6691, 0x6693, 0x6695, 0x6699, 0x669A,
  0x752A, 0x752B, 0x752C, 0x752F, 0x7530, 0x7531, 0x7534, 0x7535, 0x7536, 0x7539, 0x753A, 0x753B,
  0x76CA, 0x76CB, 0x76CC, 0x76CF, 0x76D0, 0x76D1, 0x76D4, 0x76D5, 0x76D6, 0x76D9, 0x76DA, 0x76DB]
def restL : List Nat := [0x6228, 0x622D, 0x62B1, 0x62B3, 0x62B4, 0x6345, 0x6350, 0x6386, 0x6387]
def cellL : List Nat := moveL ++ restL

/-- place of an address in the packed number, before it is known whether the cell is followed -/
def slot0 (a : Nat) : Nat :=
  bif Nat.blt a 0x6200 then 511 else bif Nat.blt a 0x62C0 then a - 0x6200 else bif Nat.blt a 0x6345 then 511 else bif Nat.blt a 0x6388 then a - 0x6285 else
  bif Nat.blt a 0x6680 then 511 else bif Nat.blt a 0x66A0 then a - 0x6570 else bif Nat.blt a 0x752A then 511 else bif Nat.blt a 0x753C then a - 0x73FA else
  bif Nat.blt a 0x76CA then 511 else bif Nat.blt a 0x76DC then a - 0x7588 else 511
/-- the places in use -/
def used : Nat := cellL.foldl (fun n a => n ||| 1 <<< slot0 a) 0
def slot (a : Nat) : Nat := let i := slot0 a; bif Nat.beq (used >>> i % 2) 1 then i else 511
def fld (N i : Nat) : Nat := (N >>> (16 * i)) % 65536
def setF (N i w : Nat) : Nat := N - (fld N i) <<< (16 * i) + w <<< (16 * i)
def put (N a v : Nat) : Nat := setF N (slot a) (256 + v)
/-- value of a cell in a row, plus 256; 0 if it is not known -/
def val (N a : Nat) : Nat := fld N (slot a)
def is (N a v : Nat) : Bool := Nat.beq (val N a) (256 + v)

/-- meaning of 16 bits: 256 + value: known; 0: the cell still has the value from the start; otherwise nothing is known -/
def codeC (w a : Nat) : Option KV := bif Nat.ble 256 w then some (.n (w - 256)) else bif Nat.beq w 0 then some (.s a) else none
def codeOf (a : Nat) : Option KV → Nat | some (.n v) => bif Nat.ble v 255 then 256 + v else 1 | some (.s b) => bif Nat.beq b a then 0 else 1 | none => 1
/-- a cell that has only one value in the table -/
def tabC (T a : Nat) : Option KV := bif constC T a then some (.n (gl T a % 256)) else none
def regK (w : Nat) : Option KV := bif Nat.ble 256 w then some (.n (w - 256)) else none
/-- what is known inside a frame: a row, and the eleven registers (0: nothing, 256 + value) -/
abbrev Kn := Nat × Nat
def knowG (B R T : Nat) (k : Kn) : Know := fun a =>
  bif Nat.blt a 0x4000 then some (.n (romb R a)) else bif Nat.ble B a then regK (fld k.2 (a - B))
  else let i := slot a; bif Nat.beq i 511 then tabC T a else codeC (fld k.1 i) a
def know (R T : Nat) (k : Kn) : Know := knowG 0x10014 R T k
/-- make the kernel compute a number before going on -/
def force {α : Type} (n : Nat) (f : Nat → α) : α := match n with | 0 => f 0 | m + 1 => f (m + 1)
/-- the row after a piece: only the cells in `sto` have changed -/
def upd (K : Know) (N : Nat) : Sto → Nat
  | [] => N
  | (a, v) :: l => let i := slot a; bif Nat.beq i 511 then upd K N l else setF (upd K N l) i (codeOf a (v.at K))
def regC (K : Know) (v : V) : Nat := match v.at K with | some (.n x) => bif Nat.ble x 255 then 256 + x else 0 | _ => 0
/-- eleven fields; the last register first -/
def regsOf (K : Know) (f : File V) : Nat := [f.yl, f.yh, f.xl, f.xh, f.l, f.h, f.e, f.d, f.c, f.b, f.a].foldl (fun n v => n * 65536 + regC K v) 0
def nxt (R T : Nat) (k : Kn) (A : AS) (f : Kn → Bool) : Bool := force (upd (know R T k) k.1 A.sto) fun N => force (regsOf (know R T k) A.f) fun G => f (N, G)
/-- a row for the next piece of code: what is not known, is again "as at the start" -/
def fresh (N : Nat) : Nat := cellL.foldl (fun n a => bif Nat.beq (fld n (slot a)) 1 then setF n (slot a) 0 else n) N

/-! ### What a row may leave open: rivets and free hammers -/
/-- first of the three picture cells of rivet `j` -/
def tileA (j : Nat) : Nat := bif Nat.beq (j % 2) 1 then 0x752A + 5 * (j / 2) else 0x76CA + 5 * (j / 2)
/-- picture of a rivet that is there (`b` = 1) or gone (0) -/
def tileV (b k : Nat) : Nat := bif Nat.beq b 0 then 0x10 else bif Nat.beq k 0 then 0xB8 else bif Nat.beq k 1 then 0xB7 else 0x10
def rivCells (j : Nat) : List Nat := [0x6292 + j, tileA j, tileA j + 1, tileA j + 2]
def putRiv (N j b : Nat) : Nat := put (put (put (put N (0x6292 + j) b) (tileA j) (tileV b 0)) (tileA j + 1) (tileV b 1)) (tileA j + 2) (tileV b 2)
def splitRiv (j N : Nat) : List Nat := bif Nat.beq (val N (0x6292 + j)) 0 then [putRiv N j 0, putRiv N j 1] else [N]
def splitCnt (N : Nat) : List Nat := (List.range 8).map fun c => put N 0x6290 (c + 1)
/-- where the hammers hang: x, y, two sizes -/
def home (k i : Nat) : Nat := bif Nat.beq i 2 then 3 else bif Nat.beq i 3 then 9 else bif Nat.beq k 0 then (bif Nat.beq i 0 then 0x1B else 0x8C) else bif Nat.beq i 0 then 0x7C else 0x64
def hamA (k : Nat) : Nat := 0x6680 + 16 * k
def splitHam (k N : Nat) : List Nat := bif is N (hamA k + 1) 0 then
  [put N (hamA k) 0, put (put (put (put (put N (hamA k) 1) (hamA k + 3) (home k 0)) (hamA k + 5) (home k 1)) (hamA k + 9) (home k 2)) (hamA k + 10) (home k 3)] else [N]

/-! WHO HOLDS A HAMMER.  Rows do not say it.  The invariant: when 6217 (hammer in use) or 6218 (just taken) is set, exactly one of the two hammers is marked as
in hand, otherwise none.  `splitW` uses it at the start of a frame, `holds` checks it at the end. -/
def noHammer (N : Nat) : Bool := is N 0x6217 0 && is N 0x6218 0
def hands (N a b : Nat) : Nat := put (put N 0x6681 a) 0x6691 b
def splitW (N : Nat) : List Nat := bif noHammer N then [hands N 0 0] else bif is N 0x6217 1 || is N 0x6218 1 then [hands N 1 0, hands N 0 1] else [hands N 0 0, hands N 1 0, hands N 0 1]
def holds (N : Nat) : Bool := bif noHammer N then is N 0x6681 0 && is N 0x6691 0 else
  (is N 0x6217 1 || is N 0x6218 1) && ((is N 0x6681 1 && is N 0x6691 0) || (is N 0x6681 0 && is N 0x6691 1))
/-- the rivets whose floor tiles may be touched from here -/
def nearRiv (N : Nat) : List Nat :=
  let x := val N 0x6203 - 256; let y := val N 0x6205 - 256
  let s := bif Nat.ble 0x3C x && Nat.ble x 0x5C then 0 else bif Nat.ble 0xA4 x && Nat.ble x 0xC4 then 1 else 8
  bif Nat.beq s 8 then [] else (List.range 4).filterMap fun k => bif Nat.ble (0x38 + 0x28 * k) y && Nat.ble y (0x60 + 0x28 * k) then some (2 * k + s) else none
def splitAll : List (Nat → List Nat) → Nat → List Nat
  | [], N => [N]
  | g :: l, N => (g N).flatMap (splitAll l)
/-- cases before J: floor tiles in the air, and the free hammers at the one moment of a jump when they can be taken -/
def splitJ (N : Nat) : List Nat := bif is N 0x6216 1 then
  splitAll ((nearRiv N).map splitRiv ++ (bif is N 0x6214 0x12 then [splitHam 0, splitHam 1] else [])) N else [N]
/-- the rivet that 1A33 takes away when it has crossed the column -/
def rivAt (N : Nat) : Nat := let a := val N 0x6205 - 257; let x := val N 0x6203 - 256
  (bif Nat.ble 0x80 a then 4 else 0) + ((bif Nat.beq (a / 32 % 2) 1 || Nat.beq (a / 32) 6 then 2 else 0) + bif Nat.ble 0x80 x then 1 else 0)
def crossing (N : Nat) : Bool := is N 0x6291 1 && !(is N 0x6203 0x4B || is N 0x6203 0xB3) && Nat.blt (val N 0x6205 - 257) 0xD0
/-- cases before R -/
def splitR (N : Nat) : List Nat := splitAll ((bif crossing N then [splitRiv (rivAt N), splitCnt] else []) ++ (bif is N 0x6216 0 && is N 0x6215 0 then (nearRiv N).map splitRiv else [])) N

/-! ### One frame -/
/-- the cells of the rivets -/
def rivL : List Nat := [0x6290, 0x6292, 0x6293, 0x6294, 0x6295, 0x6296, 0x6297, 0x6298, 0x6299,
  0x752A, 0x752B, 0x752C, 0x752F, 0x7530, 0x7531, 0x7534, 0x7535, 0x7536, 0x7539, 0x753A, 0x753B,
  0x76CA, 0x76CB, 0x76CC, 0x76CF, 0x76D0, 0x76D1, 0x76D4, 0x76D5, 0x76D6, 0x76D9, 0x76DA, 0x76DB]
def hamL : List Nat := [0x6680, 0x6683, 0x6685, 0x6689, 0x668A, 0x6690, 0x6693, 0x6695, 0x6699, 0x669A]
/-- the cell has the same value at the end (`N'`, before `fresh`) as at the start (`N`) -/
def same (N N' a : Nat) : Bool := let w := val N' a; Nat.beq w 0 || (Nat.ble 256 w && Nat.beq w (val N a))
/-- only cells that `M` speaks about are known -/
def clean (N : Nat) : Bool := restL.all fun a => Nat.beq (val N a) 0

/-! Time: the play frame is at least the least time for the set of rivets left, plus one of nine distances (since each rivet, and since the start:
16 bits each, in `w`), plus `k`, the frames since `w` was written down. -/
/-- the distances of a row in the table are covered -/
def wle (w' w k : Nat) : Bool := (List.range 9).all fun i => Nat.ble (fld w' i) (fld w i + k)
/-- only the distance since rivet `j` -/
def onlyW (j : Nat) : Nat := [8, 7, 6, 5, 4, 3, 2, 1, 0].foldl (fun n i => n * 65536 + bif Nat.beq i j then 0 else 20000) 0

section
variable (DD : Nat)
/-- a rivet goes: the table `DD` of least distances from nine sources to a rivet must allow it -/
def evTime (j w k : Nat) : Bool := (List.range 9).all fun i => Nat.ble (fld DD (9 * j + i)) (fld w i + k)
def inR (v a b : Nat) : Bool := Nat.ble (256 + a) v && Nat.ble v (256 + b)
/-- the hammer `k` at the end of R: free and as before, or used up, or in hand and low enough; or in hand and not moved (he has just died): then it is
where it was in the frame before, which `M` knows to be low enough unless the row knows its size, that is, unless it was taken in this very frame -/
def hamEnd (N N1 : Nat) (k : Nat) : Bool :=
  (is N1 (hamA k + 1) 0 && (is N1 (hamA k) 0 || (is N (hamA k + 1) 0 && ([0, 3, 5, 9, 10].all fun i => same N N1 (hamA k + i))))) ||
  (is N1 (hamA k + 1) 1 && ((is N1 (hamA k + 10) 3 && inR (val N1 (hamA k + 5)) 0x5A 255) || (is N1 (hamA k + 10) 6 && inR (val N1 (hamA k + 5)) 0x6A 255))) ||
  (is N1 (hamA k + 1) 1 && (is N (hamA k + 1) 1 && (Nat.beq (val N (hamA k + 10)) 0 && ([0, 3, 5, 9, 10].all fun i => same N N1 (hamA k + i)))))
/-- he touches one of the two squares -/
def touching (N : Nat) : Bool := let x := val N 0x6203; let y := val N 0x6205
  (inR x 0x68 0x72 || (inR x 0x73 0x7E || (inR x 0x82 0x8C || inR x 0x8D 0x98))) && (inR y 0x43 0x4F || inR y 0x50 0x5D)
/-- the rivet `j` has been taken, and nothing else about the rivets has changed -/
def took (N N1 j : Nat) : Bool :=
  Nat.blt j 8 && (is N (0x6292 + j) 1 && (is N1 (0x6292 + j) 0 && (is N1 (tileA j) 0x10 && (is N1 (tileA j + 1) 0x10 && (is N1 (tileA j + 2) 0x10 &&
    (Nat.ble 257 (val N 0x6290) && (Nat.beq (val N 0x6290) (val N1 0x6290 + 1) && (rivL.all fun a => same N N1 a || (Nat.beq a 0x6290 || (rivCells j).any (Nat.beq a))))))))))
/-- the end of R: rivets and hammers as they must be, and the check `q` of what follows (row, distances, frames since) -/
def finR (q : Nat → Nat → Nat → Bool) (N w k : Nat) (K : Kn) (A : AS) : Bool :=
  force (upd (know rom TR K) K.1 A.sto) fun N1 =>
  (restL.all fun a => same N N1 a) && (hamEnd N N1 0 && (hamEnd N N1 1 &&
    let go (w k : Nat) : Bool := is N1 0x6200 0 || (is N1 0x6200 1 && (touching N1 || (holds N1 && force (fresh N1) fun N' => q N' w k)))
    bif rivL.all (same N N1) then go w (k + 1) else force (rivAt N) fun j => took N N1 j && (evTime DD j w (k + 1) && go (onlyW j) 0)))
def runR (q : Nat → Nat → Nat → Bool) (w k N : Nat) : Bool :=
  (splitR N).all fun N => force N fun N => clean N && runP (know rom TR) (nxt rom TR) TR (atP LR) gR (finD (know rom TR) EsR (finR DD q N w k)) 8 0 (N, 0)
/-- the hammer `k` after J: as before, or just taken, and then its size is known -/
def hamJ (N N1 : Nat) (k : Nat) : Bool := (same N N1 (hamA k + 1) && (Nat.ble 256 (val N1 (hamA k + 10)) || Nat.blt (val N (hamA k + 10)) 256)) || (is N1 (hamA k + 1) 1 && Nat.ble 256 (val N1 (hamA k + 10)))
/-- J changes no rivet, and no free hammer except by taking it -/
def endJ (q : Nat → Bool) (N : Nat) (K : Kn) (A : AS) : Bool :=
  force (upd (know rom TJ K) K.1 A.sto) fun N1 => (restL.all fun a => same N N1 a) && ((rivL.all fun a => same N N1 a) && ((hamL.all fun a => same N N1 a) &&
    (hamJ N N1 0 && (hamJ N N1 1 && force (fresh N1) q))))
/-- J1, from the return of the hammer test 2853 -/
def runJ1 (q : Nat → Bool) (N : Nat) : Bool := clean N && runP (know rom TJ) (nxt rom TJ) TJ (atP LJ) gJ (finD (know rom TJ) EsJ (fun K A => !Nat.beq A.pc 0x2853 && endJ q N K A)) 16 24 (N, 0)
def finJ (q : Nat → Bool) (N : Nat) (K : Kn) (A : AS) : Bool := bif Nat.beq A.pc 0x2853 then endJ (runJ1 q) N K A else endJ q N K A
def runJ (q : Nat → Bool) (N : Nat) : Bool :=
  (splitAll [splitW, splitJ] N).all fun N => force N fun N => clean N && runP (know rom TJ) (nxt rom TJ) TJ (atP LJ) gJ (finD (know rom TJ) EsJ (finJ q N)) 16 0 (N, 0)
/-- one play frame from the row `N`; `q` checks every outcome in which he is alive and does not touch a square -/
def frame (q : Nat → Nat → Nat → Bool) (N w k : Nat) : Bool := runJ (runR DD q w k) N
end

/-! ### The tables of rows, and flights -/
/-- on the ground (14 cells; three more on a ladder) -/
def groundL : List Nat := [0x6200, 0x6203, 0x6205, 0x620F, 0x6215, 0x6216, 0x6217, 0x6218, 0x621E, 0x621F, 0x6220, 0x6221, 0x6222, 0x6291]
def ladderL : List Nat := 0x621A :: 0x621B :: 0x621C :: groundL
/-- in the air, without the rivets -/
def flyL : List Nat := [0x6200, 0x6203, 0x6204, 0x6205, 0x6206, 0x620E, 0x620F, 0x6210, 0x6211, 0x6212, 0x6213, 0x6214, 0x6215, 0x6216, 0x6217, 0x6218, 0x621E, 0x621F, 0x6220, 0x6221, 0x6222, 0x6291]
/-- in the air: what is kept from frame to frame, and what a row for the first frame of a flight knows.  The rivets belong to it: he falls because one is
missing, and it must not be back on the next frame. -/
def firstL : List Nat := flyL ++ rivL.tail
/-- the fields of the cells `l`, side by side -/
def enc (l : List Nat) (N : Nat) : Nat := l.foldl (fun c a => c * 65536 + val N a) 0
/-- the row that knows just these fields -/
def dec : List Nat → Nat → Nat → Nat
  | [], _, N => N
  | a :: l, c, N => dec l (c / 65536) (setF N (slot a) (c % 65536))
/-- a search tree -/
inductive Tab | nil | node (l : Tab) (c w : Nat) (r : Tab)
def Tab.find : Tab → Nat → Option Nat
  | .nil, _ => none
  | .node l c w r, x => bif Nat.blt x c then l.find x else bif Nat.beq x c then some w else r.find x
def Tab.all (p : Nat → Nat → Bool) : Tab → Bool
  | .nil => true
  | .node l c w r => p c w && (l.all p && r.all p)
def maskOf (l : List Nat) : Nat := l.foldl (fun n a => n ||| 65535 <<< (16 * slot a)) 0
def airM : Nat := maskOf firstL

section
variable (DD : Nat) (GG GL FF : Tab)
def inTab (t : Tab) (l : List Nat) (N w k : Nat) : Bool := match t.find (enc l N) with | some w' => wle w' w k | none => false
/-- on the ground: in one of the two tables -/
def qGround (N w k : Nat) : Bool := is N 0x6216 0 && bif is N 0x6215 0 then inTab GG groundL N w k else inTab GL ladderL N w k
/-- in the air: a listed row that needs at most `n` more frames (field 9 of its `w`) -/
def inFly (n N w k : Nat) : Bool := match FF.find (enc firstL N) with | some w' => Nat.ble (fld w' 9) n && wle w' w k | none => false
/-- after a frame that began on the ground: in a table of the ground, or at a listed row in the air -/
def qStep (N w k : Nat) : Bool := bif is N 0x6216 1 then inFly FF 120 N w k else qGround GG GL N w k
/-- a flight of at most `n` more frames, until he stands in a table of the ground, or is dead, or is at another listed row.  (Without the last way out,
frames with several equal outcomes would multiply the work: about 10^115 frames for some flights.) -/
def fly : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | n + 1, N, w, k => frame DD (fun N w k => bif is N 0x6216 1 then (inFly FF n N w k || force (N &&& airM) fun N => fly n N w k) else qGround GG GL N w k) N w k
def rowG (l : List Nat) (c w : Nat) : Bool := force (dec l.reverse c 0) fun N => frame DD (qStep GG GL FF) N w 0
def rowF (c w : Nat) : Bool := force (dec firstL.reverse c 0) fun N => fly DD GG GL FF (fld w 9) N w 0
end
end DK.Row
