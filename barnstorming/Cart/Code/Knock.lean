import Cart.Code.Logic5
/-! # The logic: one frame of being knocked (`$F903` to `$F999`) -/
namespace Barn.Code
open Barn Mach Mos Atari Sym

variable {K : Nat → Nat} {P : MS → Prop} {S : Barn.State} {i : Input} {v w : Nat}

def falls : List SState := eval_states% (go [0xF94A, 0xF956] (at' 0xF903)).getD []
theorem falls_run : go [0xF94A, 0xF956] (at' 0xF903) = some falls := by decide +kernel
def throws : List SState := eval_states% (go [0xF956, 0xF999] (at' 0xF94A)).getD []
theorem throws_run : go [0xF956, 0xF999] (at' 0xF94A) = some throws := by decide +kernel
def picks : List SState := eval_states% (go [0xF999] (at' 0xF956)).getD []
theorem picks_run : go [0xF999] (at' 0xF956) = some picks := by decide +kernel

/-- The height during a knock. -/
def tumble (S : Barn.State) : Barn.State := { S with hit := false, y := knockY S.kst S.f S.y }
/-- Kind of the knock, and the move that goes with it. -/
def throwOff (S : Barn.State) : Barn.State :=
  { S with kst := knockKind cart S, vx := if knockKind cart S = 2 then 0 else 4, dx := if knockKind cart S = 2 then 255 else 1 }

theorem knocked_eq (S : Barn.State) : knocked cart S = throwOff (tumble S) := rfl

theorem fall_step {s : MS} (hs : SRel rom (env K s.ram) (at' 0xF903) s) (hb : s.Bytes) (A : Abs s.ram S) (hv : s.ram 4 = v)
    (hk : s.ram 0x75 = cart.kind S.idx) (hy : 20 ≤ S.y ∧ S.y ≤ 125)
    (next1 : ∀ t, SRel rom (env K t.ram) (at' 0xF94A) t → t.Bytes → Abs t.ram (tumble S) → t.ram 4 = v → t.ram 0x75 = cart.kind S.idx → Go K P t)
    (next2 : 128 ≤ S.kst → ∀ t, SRel rom (env K t.ram) (at' 0xF956) t → t.Bytes → Abs t.ram (tumble S) → t.ram 4 = v →
      t.ram 0x75 = cart.kind S.idx → Go K P t) : Then K P s := by
  have h1 := A.f
  have h2 := A.y
  have h3 := A.kst
  have b1 := hb.ram 0x2A
  paths falls_run falls
  all_goals first
    | (path_to (at' 0xF94A) [0x0F, 0x31]
       refine next1 t h1 hbt ?_ ((u _ rfl rfl).trans hv) ((u _ rfl rfl).trans hk)
       have key : t.ram 0x0F = knockY S.kst S.f S.y ∧ knockY S.kst S.f S.y ≤ 200 := by
         unfold knockY; dsimp only; ifs; omega
       unfold tumble
       keep_abs A e but y hit yR
       · exact key.1
       · show t.ram 0x31 / 128 = 0; omega
       · exact key.2)
    | (path_to (at' 0xF956) [0x0F, 0x31]
       refine next2 (by omega) t h1 hbt ?_ ((u _ rfl rfl).trans hv) ((u _ rfl rfl).trans hk)
       old 0x0F
       have key : t.ram 0x0F = knockY S.kst S.f S.y ∧ knockY S.kst S.f S.y ≤ 200 := by
         unfold knockY; dsimp only; ifs; omega
       unfold tumble
       keep_abs A e but y hit yR
       · exact key.1
       · show t.ram 0x31 / 128 = 0; omega
       · exact key.2)

theorem throw_abs {ram ram' : Nat → Nat} (A : Abs ram S) (e : ∀ i, memN (allBut [0x2A, 0x56, 0x58]) i = true → ram' i = ram i)
    (h : ram' 0x2A = knockKind cart S ∧ (knockKind cart S = 2 ∧ ram' 0x56 = 0 ∧ ram' 0x58 = 255 ∨
      knockKind cart S ≠ 2 ∧ ram' 0x56 = 4 ∧ ram' 0x58 = 1)) : Abs ram' (throwOff S) := by
  unfold throwOff
  obtain ⟨h0, h⟩ := h
  generalize knockKind cart S = k at h h0
  keep_abs A e but vx dx kst vxR
  · dsimp only; arith
  · dsimp only; arith
  · exact h0
  · dsimp only; arith

theorem pick_step {s : MS} (hs : SRel rom (env K s.ram) (at' 0xF956) s) (hb : s.Bytes) (A : Abs s.ram S) (hv : s.ram 4 = v)
    (hk : s.ram 0x75 = cart.kind S.idx) (h7 : 128 ≤ S.kst)
    (next : ∀ t, SRel rom (env K t.ram) (at' 0xF999) t → t.Bytes → Abs t.ram (throwOff S) → t.ram 4 = v → Go K P t) : Then K P s := by
  have h1 := A.y
  have h2 := A.xb
  have h3 := A.x0
  have h4 : knockKind cart S = if cart.kind S.idx % 2 = 1 then (if S.x0 < 32 then 0 else 2) else if 57 ≤ S.xb then 2 else if S.y < 90 then 0 else 1 :=
    ite_eq_left h7
  generalize cart.kind S.idx = kd at hk h4
  paths picks_run picks
  all_goals
    path_to (at' 0xF999) [0x2A, 0x56, 0x58]
    refine next t h1 hbt (throw_abs A e ?_) ((u _ rfl rfl).trans hv)
    clear h1 e u next hs ht hb hbt
    generalize knockKind cart S = kk at h4 ⊢
    split at h4 <;> split at h4 <;> first | omega | (split at h4 <;> omega)

theorem throw_step {s : MS} (hs : SRel rom (env K s.ram) (at' 0xF94A) s) (hb : s.Bytes) (A : Abs s.ram S) (hv : s.ram 4 = v)
    (hk : s.ram 0x75 = cart.kind S.idx) (h7 : S.kst < 128 → S.kst ≤ 2)
    (next : ∀ t, SRel rom (env K t.ram) (at' 0xF999) t → t.Bytes → Abs t.ram (throwOff S) → t.ram 4 = v → Go K P t) : Then K P s := by
  have h1 := A.kst
  have b1 := hb.ram 0x2A
  paths throws_run throws
  all_goals first
    | (path_to (at' 0xF956) []
       exact (pick_step h1 hbt (A.congr fun i hi => u i (by revert i; decide) (by revert i; decide)) ((u _ rfl rfl).trans hv)
         ((u _ rfl rfl).trans hk) (by omega) next).go h1 rfl)
    | (path_to (at' 0xF999) [0x2A, 0x56, 0x58]
       refine next t h1 hbt (throw_abs A e ?_) ((u _ rfl rfl).trans hv)
       rw [show knockKind cart S = S.kst from ite_eq_right (by omega)]
       omega)

/-- The whole knock. -/
theorem knocked_step {s : MS} (hs : SRel rom (env K s.ram) (at' 0xF903) s) (hb : s.Bytes) (A : Abs s.ram S) (hv : s.ram 4 = v)
    (hk : s.ram 0x75 = cart.kind S.idx) (hy : 20 ≤ S.y ∧ S.y ≤ 125) (h7 : S.kst < 128 → S.kst ≤ 2)
    (next : ∀ t, SRel rom (env K t.ram) (at' 0xF999) t → t.Bytes → Abs t.ram (knocked cart S) → t.ram 4 = v → Go K P t) : Then K P s :=
  fall_step hs hb A hv hk hy
    (fun t ht hbt At hvt hkt => (throw_step ht hbt At hvt hkt h7 next).go ht rfl)
    (fun h8 t ht hbt At hvt hkt => (pick_step ht hbt At hvt hkt h8 next).go ht rfl)

end Barn.Code
