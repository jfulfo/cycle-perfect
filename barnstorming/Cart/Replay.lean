import Cart.Data
import Barn.Main
import Barn.Movies
/-!
# The two movies, checked frame by frame

`trace%` runs a movie while this file is compiled and writes all states down in one number.  The kernel then only checks
that each state follows from the one before; the way in which the number was found does not matter.
-/
namespace Barn
open Lean Elab Term

/-! ### Trace checker -/

def fld (row k : Nat) : Nat := row >>> (16 * k) % 65536
def flg (row k : Nat) : Bool := row >>> (16 * k) % 65536 == 1

def unpackLane (row k : Nat) : Lane :=
  { x := fld row k, copy := fld row (k + 1), num := fld row (k + 2), typ := fld row (k + 3), anim := fld row (k + 4),
    hit := flg row (k + 5), tmr := fld row (k + 6) }

def unpack (r : Nat) : State :=
  { f := fld r 0, on := flg r 1, over := flg r 2, fin := flg r 3, time := fld r 4, quiet := fld r 5, y := fld r 6,
    vy := fld r 7, vx := fld r 8, dx := fld r 9, dy := fld r 10, fx := fld r 11, fy := fld r 12, x0 := fld r 13,
    xb := fld r 14, wide := flg r 15, idx := fld r 16, hit := flg r 17, tmr := fld r 18, kst := fld r 19, fall := fld r 20,
    cd := fld r 21, left := fld r 22, gf := fld r 23, gi := fld r 24, dc := fld r 25, f1 := fld r 26, f2 := fld r 27,
    pa := fld r 28, wa := fld r 29, g1 := unpackLane r 30, g2 := unpackLane r 37, g3 := unpackLane r 44 }

/-- State number `i` of a trace. -/
def st (T i : Nat) : State := unpack (T >>> (1024 * i) % 2 ^ 1024)

def laneFields (g : Lane) : List Nat := [g.x, g.copy, g.num, g.typ, g.anim, g.hit.toNat, g.tmr]
def pack (s : State) : Nat :=
  ([s.f, s.on.toNat, s.over.toNat, s.fin.toNat, s.time, s.quiet, s.y, s.vy, s.vx, s.dx, s.dy, s.fx, s.fy, s.x0, s.xb,
    s.wide.toNat, s.idx, s.hit.toNat, s.tmr, s.kst, s.fall, s.cd, s.left, s.gf, s.gi, s.dc, s.f1, s.f2, s.pa, s.wa] ++
    laneFields s.g1 ++ laneFields s.g2 ++ laneFields s.g3).foldr (fun a b => b * 65536 + a) 0

def toIn (k : Keys) (l r : Bool) : Input :=
  { up := k.up, down := k.down, button := k.button, reset := k.reset, other := k.other, leftA := l, rightA := r }

/-- `p`: keys in the frame before, `l` and `r`: switches in the frame before. -/
def walk (W : World) (T : Nat) : List Keys → Keys → Bool → Bool → Nat → Bool
  | [], _, _, _, _ => true
  | k :: ks, p, l, r, i =>
    bif l ^^ (k.togLeft && !p.togLeft) then
      bif r ^^ (k.togRight && !p.togRight) then
        decide (frame W (st T i) (toIn k true true) = st T (i + 1)) && walk W T ks k true true (i + 1)
      else decide (frame W (st T i) (toIn k true false) = st T (i + 1)) && walk W T ks k true false (i + 1)
    else
      bif r ^^ (k.togRight && !p.togRight) then
        decide (frame W (st T i) (toIn k false true) = st T (i + 1)) && walk W T ks k false true (i + 1)
      else decide (frame W (st T i) (toIn k false false) = st T (i + 1)) && walk W T ks k false false (i + 1)

theorem walk_cons (W : World) (T : Nat) (k : Keys) (ks : List Keys) (p : Keys) (l r : Bool) (i : Nat)
    (h : walk W T (k :: ks) p l r i = true) :
    frame W (st T i) (toIn k (l ^^ (k.togLeft && !p.togLeft)) (r ^^ (k.togRight && !p.togRight))) = st T (i + 1) ∧
      walk W T ks k (l ^^ (k.togLeft && !p.togLeft)) (r ^^ (k.togRight && !p.togRight)) (i + 1) = true := by
  unfold walk at h
  generalize (l ^^ (k.togLeft && !p.togLeft)) = l' at h ⊢
  generalize (r ^^ (k.togRight && !p.togRight)) = r' at h ⊢
  cases l' <;> cases r' <;> simpa using h

/-- What is known of the frame before frame `i`. -/
def Before (m : Movie) (i : Nat) (p : Keys) (l r : Bool) : Prop :=
  (i = 0 ∧ p = {} ∧ l = false ∧ r = false) ∨
  (∃ j, i = j + 1 ∧ p = m.keys j ∧ l = switchA (fun j => (m.keys j).togLeft) j ∧ r = switchA (fun j => (m.keys j).togRight) j)

theorem walk_run (W : World) (T : Nat) (m : Movie) (ks : List Keys) :
    ∀ (pre : List Keys) (p : Keys) (l r : Bool), m = pre ++ ks → Before m pre.length p l r →
      walk W T ks p l r pre.length = true → (∀ n, n ≤ pre.length → run W m.input n = st T n) →
      ∀ n, n ≤ m.length → run W m.input n = st T n := by
  induction ks with
  | nil => intro pre p l r hm _ _ h n hn; exact h n (by simpa [hm] using hn)
  | cons k ks ih =>
    intro pre p l r hm hb hw h
    obtain ⟨h1, h2⟩ := walk_cons W T k ks p l r _ hw
    have hk : m.keys pre.length = k := by unfold Movie.keys; rw [hm]; simp
    have hl : (l ^^ (k.togLeft && !p.togLeft)) = switchA (fun j => (m.keys j).togLeft) pre.length ∧
        (r ^^ (k.togRight && !p.togRight)) = switchA (fun j => (m.keys j).togRight) pre.length := by
      rcases hb with ⟨a, b, c, d⟩ | ⟨j, a, b, c, d⟩
      · rw [a] at hk ⊢; rw [b, c, d]; simp [switchA, hk]
      · rw [a] at hk ⊢; rw [b, c, d]; simp [switchA, hk]
    rw [hl.1, hl.2] at h1 h2
    have hlen : (pre ++ [k]).length = pre.length + 1 := by simp
    refine ih (pre ++ [k]) k _ _ (by simp [hm]) ?_ (by rw [hlen]; exact h2) ?_
    · right; exact ⟨pre.length, hlen, hk.symm, rfl, rfl⟩
    · intro n hn
      rw [hlen] at hn
      by_cases e : n ≤ pre.length
      · exact h n e
      · have : n = pre.length + 1 := by omega
        rw [this]
        show frame W (run W m.input pre.length) (m.input pre.length) = _
        rw [h _ (Nat.le_refl _), ← h1]
        congr 1
        unfold Movie.input toIn; dsimp only; rw [hk]

/-- Frames without a key. -/
def blank (n : Nat) : List Keys := List.replicate n ({} : Keys)

/-- Empty frames at the end change nothing. -/
theorem input_pad (m : Movie) (n : Nat) : Movie.input (m ++ blank n) = m.input := by
  have : Movie.keys (m ++ blank n) = m.keys := by
    funext i
    unfold Movie.keys blank
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
    split
    · rfl
    · rename_i h
      rw [List.getElem?_replicate, List.getElem?_eq_none (by omega)]
      split <;> rfl
  unfold Movie.input; rw [this]

theorem finishes_of_trace (W : World) (T : Nat) (m : Movie) (k n : Nat) (h0 : st T 0 = powerOn)
    (hl : m.length + k = n + 1) (hw : walk W T (m ++ blank k) {} false false 0 = true)
    (h1 : ((st T (n + 1)).on && (st T (n + 1)).fin) = true) (h2 : ∀ i, i < n + 1 → (st T i).fin = false) :
    FinishesAt W m.input n := by
  have := walk_run W T (m ++ blank k) (m ++ blank k) [] {} false false rfl
    (.inl ⟨rfl, rfl, rfl, rfl⟩) hw (fun i hi => by
      have : i = 0 := Nat.le_zero.mp hi
      rw [this, h0]; rfl)
  rw [input_pad] at this
  have hlen : (m ++ blank k).length = n + 1 := by simp [blank, hl]
  rw [hlen] at this
  constructor
  · rw [this _ (Nat.le_refl _)]
    rw [Bool.and_eq_true] at h1; exact h1
  · intro i hi h
    rw [this i (by omega)] at h
    have := h.2; rw [h2 i hi] at this; cases this

/-! ### The traces -/

def traceOf (W : World) (m : Movie) (n : Nat) : Nat := Id.run do
  let mut s := powerOn
  let mut rows := #[pack s]
  let mut p : Keys := {}
  let mut l := false
  let mut r := false
  for i in [0:n] do
    let k := m.keys i
    l := l ^^ (k.togLeft && !p.togLeft)
    r := r ^^ (k.togRight && !p.togRight)
    s := frame W s (toIn k l r)
    p := k
    rows := rows.push (pack s)
  return rows.foldr (fun a b => b <<< 1024 ||| a) 0

elab "trace%" n:num : term => do
  return mkRawNatLit (if n.getNat == 912 then traceOf cart igt912 913 else traceOf cart short913 914)

def trace912 : Nat := trace% 912
def trace913 : Nat := trace% 913

/-- **`runs/igt912.bk2` (867 frames of input) finishes in movie frame 912.** -/
theorem igt912_finishes : FinishesAt cart igt912.input 912 :=
  finishes_of_trace cart trace912 igt912 46 912 (by decide +kernel) (by rw [igt912_length]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- **`runs/short913.bk2` (834 frames of input) finishes in movie frame 913.** -/
theorem short913_finishes : FinishesAt cart short913.input 913 :=
  finishes_of_trace cart trace913 short913 80 913 (by decide +kernel) (by rw [short913_length]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- **The earliest finish is movie frame 912**: no stream of inputs without Reset in frame 0 does better, and
`igt912` does as well. -/
theorem cart_finish : (∀ (inp : Nat → Input) (n : Nat), (inp 0).reset = false → FinishesAt cart inp n → 912 ≤ n) ∧
    (igt912.input 0).reset = false ∧ FinishesAt cart igt912.input 912 :=
  ⟨fun inp n h0 h => finish_bound cart cart_facts cart_goose inp h0 n h, by decide +kernel, igt912_finishes⟩

end Barn
