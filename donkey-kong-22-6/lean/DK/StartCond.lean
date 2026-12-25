import DK.Main
import DK.Seg.MA
import DK.Seg.MC
import DK.Start
/-!
# The start condition of the theorem, made runnable

`StartCond` is the hypothesis of `not_completed` (DK/Top/Proof.lean), word for word; the theorem is stated with it.  Lean itself derives a test from the
text: `decide (StartCond s)` is true exactly if the condition holds.  StartMain.lean runs this test on states recorded in MAME and in our emulator.
-/
namespace DK
open DK.Row
/-- A start of level 22, screen 6 -/
def StartCond (s : S) : Prop := (Start rom Seg.MA.T s ∨ Start rom Seg.MC.T s) ∧ StartMove s.m.ram

/-- all cells: RAM 6000-6BFF, picture 7400-77FF, and the interrupt mask -/
def allCells : List Nat := List.range' 0x6000 0xC00 ++ (List.range' 0x7400 0x400 ++ [maskCell])
theorem allCells_iff {a : Nat} : a ∈ allCells ↔ isCell a = true := by
  unfold allCells isCell isRam
  simp only [List.mem_append, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false, Bool.or_eq_true, within_iff, Nat.beq_eq]
  omega
instance (c g x : Nat) : Decidable (ExtraV c g x) := by unfold ExtraV; infer_instance
instance (T a x : Nat) : Decidable (Extra T a x) := by unfold Extra; infer_instance
instance (T : Nat) (r : Ram) : Decidable (Fits T r) :=
  decidable_of_iff (∀ a ∈ allCells, r a < 256 ∧ (choiceC (cls T a) = false → gl T a % 256 ≤ r a ∧ r a ≤ gl T a / 256 % 256) ∧ Extra T a (r a))
    ⟨fun h a ha => h a (allCells_iff.2 ha), fun h a ha => h a (allCells_iff.1 ha)⟩
def regList : List R := [.a, .b, .c, .d, .e, .h, .l, .xh, .xl, .yh, .yl, .sf, .zf, .hf, .pf, .nf, .cy, .xf, .t, .u]
theorem regList_all (q : R) : q ∈ regList := by cases q <;> decide
instance (f : File Nat) : Decidable (∀ q, f.get q ≤ (topF.get q).hi) :=
  decidable_of_iff (∀ q ∈ regList, f.get q ≤ (topF.get q).hi) ⟨fun h q => h q (regList_all q), fun h q _ => h q⟩
instance (R T : Nat) (s : S) : Decidable (AtTop R T s) :=
  decidable_of_iff (s.m.rom = R ∧ s.pc = 0x2BD ∧ s.sp = 0x6C00 ∧ (∀ q, s.f.get q ≤ (topF.get q).hi) ∧ Fits T s.m.ram)
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩
instance (f : Nat) (r : Ram) : Decidable (Tm f r) := by unfold Tm; infer_instance
instance (r : Ram) : Decidable (NoHit r) := by unfold NoHit; infer_instance
instance (R T : Nat) (s : S) : Decidable (Start R T s) :=
  decidable_of_iff (AtTop R T s ∧ Tm 0 s.m.ram ∧ NoHit s.m.ram) ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩
instance (r : Ram) : Decidable (StartMove r) := by unfold StartMove; infer_instance
instance (s : S) : Decidable (StartCond s) := by unfold StartCond; infer_instance

/-- A recorded state: RAM, picture, mask, then the bytes a f b c d e h l ixh ixl iyh iyl, stack pointer and program counter (high byte first).
`R` is the ROM that was running. -/
def recorded (R : Nat) (b : ByteArray) : S :=
  let g (i : Nat) : Nat := (b.get! i).toNat
  let v (i : Nat) : Nat := g (0x1001 + i)
  let bit (n : Nat) : Nat := v 1 / 2 ^ n % 2
  { f := { a := v 0, b := v 2, c := v 3, d := v 4, e := v 5, h := v 6, l := v 7, xh := v 8, xl := v 9, yh := v 10, yl := v 11,
           sf := bit 7, zf := bit 6, hf := bit 4, pf := bit 2, nf := bit 1, cy := bit 0, xf := v 1 &&& 0x28, t := 0, u := 0 }
    sp := v 12 * 256 + v 13, pc := v 14 * 256 + v 15
    m := { rom := R, ram := fun a => bif within 0x6000 0x6C00 a then g (a - 0x6000) else bif within 0x7400 0x7800 a then g (a - 0x7400 + 0xC00)
             else bif Nat.beq a maskCell then g 0x1000 else 0, io := fun _ => 0, x := 0 } }
end DK
