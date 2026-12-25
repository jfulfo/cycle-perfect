import DK.Link
import DK.Ex.J
import DK.Ex.R
import DK.Seg.J1c
import DK.Seg.E1
import DK.Seg.E2
import DK.Seg.K1
import DK.Seg.K3
/-! The exact pieces of J and R fit together, and their ends fit the segments that follow (checked by the kernel). -/
set_option maxRecDepth 100000
namespace DK.Ex
def EsR : List (Nat × AS) := [(Seg.E2.T, aE2)]
def EsJ : List (Nat × AS) := [(Seg.E1.T, aE1), (Seg.K3.T, aK3), (Seg.K1.T, aK1)]
theorem pRa_ok : pieceOk TR LR gR EsR ⟨ARa, DRa, 4000, tRa⟩ = true := by decide +kernel
theorem pRb_ok : pieceOk TR LR gR EsR ⟨ARb, DRb, 4000, tRb⟩ = true := by decide +kernel
theorem pRc1_ok : pieceOk TR LR gR EsR ⟨ARc1, DRc1, 4000, tRc1⟩ = true := by decide +kernel
theorem pRc2_ok : pieceOk TR LR gR EsR ⟨ARc2, DRc2, 4000, tRc2⟩ = true := by decide +kernel
theorem pRd_ok : pieceOk TR LR gR EsR ⟨ARd, DRd, 4000, tRd⟩ = true := by decide +kernel
theorem pRe_ok : pieceOk TR LR gR EsR ⟨ARe, DRe, 4000, tRe⟩ = true := by decide +kernel
theorem chainR : ChainOk rom TR LR gR EsR where
  self := by decide +kernel
  ends := by
    intro e he
    simp only [EsR, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl
    all_goals decide +kernel
  ok := by
    intro p hp
    simp only [LR, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨pRa_ok, tRa_ok⟩
    · exact ⟨pRb_ok, tRb_ok⟩
    · exact ⟨pRc1_ok, tRc1_ok⟩
    · exact ⟨pRc2_ok, tRc2_ok⟩
    · exact ⟨pRd_ok, tRd_ok⟩
    · exact ⟨pRe_ok, tRe_ok⟩
theorem pJ1a_ok : pieceOk TJ LJ gJ EsJ ⟨AJ1a, DJ1a, 4000, tJ1a⟩ = true := by decide +kernel
theorem pJ1b_ok : pieceOk TJ LJ gJ EsJ ⟨AJ1b, DJ1b, 4000, tJ1b⟩ = true := by decide +kernel
theorem pJ1c_ok : pieceOk TJ LJ gJ EsJ ⟨AJ1c, DJ1c, 4000, tJ1c⟩ = true := by decide +kernel
theorem pJ2_ok : pieceOk TJ LJ gJ EsJ ⟨AJ2, DJ2, 4000, tJ2⟩ = true := by decide +kernel
theorem pJ3_ok : pieceOk TJ LJ gJ EsJ ⟨AJ3, DJ3, 4000, tJ3⟩ = true := by decide +kernel
theorem pJ4_ok : pieceOk TJ LJ gJ EsJ ⟨AJ4, DJ4, 4000, tJ4⟩ = true := by decide +kernel
theorem pJ5_ok : pieceOk TJ LJ gJ EsJ ⟨AJ5, DJ5, 4000, tJ5⟩ = true := by decide +kernel
theorem pJ6_ok : pieceOk TJ LJ gJ EsJ ⟨AJ6, DJ6, 4000, tJ6⟩ = true := by decide +kernel
theorem pJ7_ok : pieceOk TJ LJ gJ EsJ ⟨AJ7, DJ7, 4000, tJ7⟩ = true := by decide +kernel
theorem pJb1_ok : pieceOk TJ LJ gJ EsJ ⟨AJb1, DJb1, 4000, tJb1⟩ = true := by decide +kernel
theorem pJb2_ok : pieceOk TJ LJ gJ EsJ ⟨AJb2, DJb2, 4000, tJb2⟩ = true := by decide +kernel
theorem pJb3_ok : pieceOk TJ LJ gJ EsJ ⟨AJb3, DJb3, 4000, tJb3⟩ = true := by decide +kernel
theorem pJc1_ok : pieceOk TJ LJ gJ EsJ ⟨AJc1, DJc1, 4000, tJc1⟩ = true := by decide +kernel
theorem pJc2a_ok : pieceOk TJ LJ gJ EsJ ⟨AJc2a, DJc2a, 4000, tJc2a⟩ = true := by decide +kernel
theorem pJc2b_ok : pieceOk TJ LJ gJ EsJ ⟨AJc2b, DJc2b, 4000, tJc2b⟩ = true := by decide +kernel
theorem pJc3_ok : pieceOk TJ LJ gJ EsJ ⟨AJc3, DJc3, 4000, tJc3⟩ = true := by decide +kernel
theorem pJc4a_ok : pieceOk TJ LJ gJ EsJ ⟨AJc4a, DJc4a, 4000, tJc4a⟩ = true := by decide +kernel
theorem pJc4b_ok : pieceOk TJ LJ gJ EsJ ⟨AJc4b, DJc4b, 4000, tJc4b⟩ = true := by decide +kernel
theorem pJc5_ok : pieceOk TJ LJ gJ EsJ ⟨AJc5, DJc5, 4000, tJc5⟩ = true := by decide +kernel
theorem pJd1_ok : pieceOk TJ LJ gJ EsJ ⟨AJd1, DJd1, 4000, tJd1⟩ = true := by decide +kernel
theorem pJd2a_ok : pieceOk TJ LJ gJ EsJ ⟨AJd2a, DJd2a, 4000, tJd2a⟩ = true := by decide +kernel
theorem pJd2b_ok : pieceOk TJ LJ gJ EsJ ⟨AJd2b, DJd2b, 4000, tJd2b⟩ = true := by decide +kernel
theorem pJd2c_ok : pieceOk TJ LJ gJ EsJ ⟨AJd2c, DJd2c, 4000, tJd2c⟩ = true := by decide +kernel
theorem pJd2d_ok : pieceOk TJ LJ gJ EsJ ⟨AJd2d, DJd2d, 4000, tJd2d⟩ = true := by decide +kernel
theorem pJj_ok : pieceOk TJ LJ gJ EsJ ⟨AJj, DJj, 4000, tJj⟩ = true := by decide +kernel
theorem pJd3_ok : pieceOk TJ LJ gJ EsJ ⟨AJd3, DJd3, 4000, tJd3⟩ = true := by decide +kernel
theorem chainJ : ChainOk rom TJ LJ gJ EsJ where
  self := by decide +kernel
  ends := by
    intro e he
    simp only [EsJ, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    all_goals decide +kernel
  ok := by
    intro p hp
    simp only [LJ, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨pJ1a_ok, tJ1a_ok⟩
    · exact ⟨pJ1b_ok, tJ1b_ok⟩
    · exact ⟨pJ1c_ok, tJ1c_ok⟩
    · exact ⟨pJ2_ok, tJ2_ok⟩
    · exact ⟨pJ3_ok, tJ3_ok⟩
    · exact ⟨pJ4_ok, tJ4_ok⟩
    · exact ⟨pJ5_ok, tJ5_ok⟩
    · exact ⟨pJ6_ok, tJ6_ok⟩
    · exact ⟨pJ7_ok, tJ7_ok⟩
    · exact ⟨pJb1_ok, tJb1_ok⟩
    · exact ⟨pJb2_ok, tJb2_ok⟩
    · exact ⟨pJb3_ok, tJb3_ok⟩
    · exact ⟨pJc1_ok, tJc1_ok⟩
    · exact ⟨pJc2a_ok, tJc2a_ok⟩
    · exact ⟨pJc2b_ok, tJc2b_ok⟩
    · exact ⟨pJc3_ok, tJc3_ok⟩
    · exact ⟨pJc4a_ok, tJc4a_ok⟩
    · exact ⟨pJc4b_ok, tJc4b_ok⟩
    · exact ⟨pJc5_ok, tJc5_ok⟩
    · exact ⟨pJd1_ok, tJd1_ok⟩
    · exact ⟨pJd2a_ok, tJd2a_ok⟩
    · exact ⟨pJd2b_ok, tJd2b_ok⟩
    · exact ⟨pJd2c_ok, tJd2c_ok⟩
    · exact ⟨pJd2d_ok, tJd2d_ok⟩
    · exact ⟨pJj_ok, tJj_ok⟩
    · exact ⟨pJd3_ok, tJd3_ok⟩
theorem startR : (linkT TR TR [] [] && (linkS TR TR aR.sto ARa.sto && linkA TR aR ARa)) = true := by decide +kernel
theorem startJ : (linkT TJ TJ [] [] && (linkS TJ TJ aJ.sto AJ1a.sto && linkA TJ aJ AJ1a)) = true := by decide +kernel
/-- 1C23, the return from the hammer test 2853, enters the chain of J at its piece `Jj` -/
theorem startJ1 : (linkT Seg.J1.T TJ [] [] && (linkS Seg.J1.T TJ aJ1.sto AJj.sto && linkA Seg.J1.T aJ1 AJj)) = true := by decide +kernel
end DK.Ex
