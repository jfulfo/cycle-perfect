import Barn.Rules
/-! The two movies, frame by frame, as runs of equal frames (made from `runs/*.input` by `tools/movies.py`). -/
namespace Barn

/-- Runs of equal frames. -/
def expand : List (Nat × Keys) → Movie
  | [] => []
  | (n, k) :: l => List.replicate n k ++ expand l

/-- `runs/igt912.bk2` -/
def igt912 : Movie := expand [
  (1, {}), (1, {reset := true}), (1, {button := true}), (2, {}), (1, {up := true}), (1, {}),
  (1, {up := true, button := true}), (1, {}), (1, {up := true}), (1, {}), (4, {up := true}),
  (1, {up := true, button := true}), (7, {up := true}), (1, {up := true, button := true}), (7, {up := true}),
  (1, {up := true, button := true}), (7, {up := true}), (1, {up := true, button := true}), (7, {up := true}),
  (1, {up := true, button := true}), (3, {up := true}), (1, {up := true, button := true}), (1, {up := true}),
  (1, {up := true, button := true}), (1, {up := true}), (1, {up := true, button := true}), (1, {}),
  (1, {up := true, button := true}), (1, {up := true}), (1, {up := true, button := true}), (1, {up := true}),
  (1, {up := true, button := true}), (1, {up := true}), (1, {up := true, button := true}), (1, {up := true}),
  (1, {up := true, button := true}), (1, {}), (1, {button := true}), (1, {}), (1, {button := true}), (1, {}),
  (1, {button := true}), (1, {}), (1, {button := true}), (1, {}), (1, {button := true}), (1, {}),
  (1, {button := true}), (1, {}), (1, {button := true}), (1, {}), (1, {button := true}), (1, {}),
  (1, {button := true}), (1, {}), (1, {button := true}), (1, {}), (1, {button := true}), (1, {}),
  (1, {button := true}), (1, {}), (1, {button := true}), (1, {}), (1, {button := true}), (1, {}),
  (1, {button := true}), (1, {}), (1, {down := true, button := true}), (1, {}), (1, {down := true, button := true}),
  (1, {}), (1, {button := true}), (1, {}), (1, {button := true}), (1, {}), (1, {button := true}), (1, {}),
  (1, {button := true}), (1, {}), (1, {button := true}), (1, {}), (1, {button := true}), (1, {}),
  (1, {button := true}), (1, {}), (1, {down := true, button := true}), (1, {}), (1, {down := true, button := true}),
  (1, {}), (1, {down := true, button := true}), (1, {}), (1, {down := true, button := true}), (1, {down := true}),
  (1, {down := true, button := true}), (1, {}), (1, {down := true, button := true}), (1, {}),
  (1, {down := true, button := true}), (1, {}), (1, {down := true, button := true}), (1, {}),
  (1, {down := true, button := true}), (1, {down := true}), (1, {down := true, button := true}), (1, {down := true}),
  (1, {down := true, button := true}), (1, {down := true}), (1, {down := true, button := true}), (1, {down := true}),
  (1, {down := true, button := true}), (1, {}), (1, {down := true, button := true}), (1, {}),
  (1, {down := true, button := true}), (1, {}), (1, {down := true, button := true}), (1, {}),
  (1, {down := true, button := true}), (1, {down := true}), (1, {down := true, button := true}), (1, {down := true}),
  (1, {down := true, button := true}), (1, {down := true}), (1, {down := true, button := true}), (1, {}),
  (1, {down := true, button := true}), (1, {}), (1, {down := true, button := true}), (1, {}), (1, {down := true}),
  (1, {}), (1, {down := true}), (1, {}), (4, {down := true}), (1, {togLeft := true, down := true}), (1, {}),
  (1, {togLeft := true}), (33, {}), (11, {down := true}), (34, {}), (1, {down := true}), (1, {togLeft := true}),
  (1, {}), (1, {togLeft := true}), (33, {}), (7, {down := true}), (23, {}), (2, {down := true}), (1, {}),
  (1, {down := true}), (6, {}), (1, {down := true}), (1, {}), (1, {down := true}), (1, {}), (1, {down := true}),
  (1, {}), (1, {down := true}), (1, {togLeft := true, down := true}), (1, {}), (1, {togLeft := true}), (33, {}),
  (13, {down := true}), (33, {}), (1, {down := true}), (1, {togLeft := true, button := true}), (1, {}),
  (1, {togLeft := true}), (33, {}), (7, {down := true}), (23, {}), (2, {down := true}), (1, {}), (1, {down := true}),
  (6, {}), (1, {down := true}), (1, {}), (1, {down := true}), (1, {}), (1, {down := true}), (1, {}),
  (1, {down := true}), (1, {togLeft := true, down := true}), (1, {}), (1, {togLeft := true}), (33, {}),
  (13, {down := true}), (33, {}), (1, {down := true}), (1, {togLeft := true}), (1, {}), (1, {togLeft := true}),
  (33, {}), (7, {down := true}), (23, {}), (2, {down := true}), (1, {}), (1, {down := true}), (6, {}),
  (1, {down := true}), (1, {}), (1, {down := true}), (1, {}), (1, {down := true}), (1, {}), (1, {down := true}),
  (1, {togLeft := true, down := true}), (1, {}), (1, {togLeft := true}), (33, {}), (13, {down := true}), (33, {}),
  (1, {down := true}), (1, {togLeft := true, button := true}), (1, {}), (1, {togLeft := true}), (33, {}),
  (7, {down := true}), (23, {}), (2, {down := true}), (1, {}), (1, {down := true}), (6, {}), (1, {down := true}),
  (1, {}), (1, {down := true}), (1, {}), (1, {down := true}), (1, {}), (1, {down := true}),
  (1, {togLeft := true, down := true}), (1, {button := true}), (1, {togLeft := true}), (33, {}), (1, {down := true})]

theorem igt912_length : igt912.length = 867 := by decide +kernel

/-- `runs/short913.bk2` -/
def short913 : Movie := expand [
  (1, {}), (1, {reset := true}), (1, {button := true}), (1, {up := true}), (1, {}), (1, {up := true}), (1, {}),
  (1, {up := true, button := true}), (1, {}), (6, {up := true}), (1, {up := true, button := true}),
  (7, {up := true}), (1, {up := true, button := true}), (7, {up := true}), (1, {up := true, button := true}),
  (7, {up := true}), (1, {up := true, button := true}), (7, {up := true}), (1, {up := true, button := true}),
  (3, {up := true}), (1, {up := true, button := true}), (1, {up := true}), (1, {up := true, button := true}),
  (1, {up := true}), (1, {up := true, button := true}), (1, {up := true}), (1, {up := true, button := true}),
  (1, {up := true}), (1, {up := true, button := true}), (1, {up := true}), (1, {up := true, button := true}),
  (1, {up := true}), (1, {up := true, button := true}), (1, {up := true}), (1, {button := true}), (1, {}),
  (1, {button := true}), (1, {}), (1, {button := true}), (1, {}), (1, {button := true}), (1, {}),
  (1, {button := true}), (1, {}), (1, {button := true}), (1, {}), (1, {button := true}), (1, {}),
  (1, {button := true}), (1, {}), (1, {button := true}), (1, {}), (1, {button := true}), (1, {}),
  (1, {button := true}), (1, {}), (1, {button := true}), (1, {}), (1, {button := true}), (1, {}),
  (1, {button := true}), (1, {}), (1, {button := true}), (1, {}), (1, {button := true}), (1, {}),
  (1, {down := true, button := true}), (1, {}), (1, {down := true, button := true}), (1, {}),
  (1, {down := true, button := true}), (1, {}), (1, {down := true, button := true}), (1, {down := true}),
  (1, {down := true, button := true}), (1, {down := true}), (1, {down := true, button := true}), (1, {}),
  (1, {down := true, button := true}), (1, {}), (1, {down := true, button := true}), (1, {}),
  (1, {down := true, button := true}), (1, {}), (1, {down := true, button := true}), (1, {down := true}),
  (1, {down := true, button := true}), (1, {down := true}), (1, {down := true, button := true}), (1, {down := true}),
  (1, {down := true, button := true}), (1, {down := true}), (1, {down := true, button := true}), (1, {}),
  (1, {down := true, button := true}), (1, {}), (1, {down := true, button := true}), (1, {}),
  (1, {down := true, button := true}), (1, {}), (1, {down := true, button := true}), (1, {down := true}),
  (1, {down := true, button := true}), (1, {down := true}), (1, {down := true, button := true}), (1, {down := true}),
  (1, {down := true, button := true}), (1, {down := true}), (1, {down := true, button := true}), (1, {}),
  (1, {down := true, button := true}), (1, {}), (1, {button := true}), (1, {}), (1, {button := true}), (1, {}),
  (1, {button := true}), (1, {}), (1, {button := true}), (1, {}), (1, {button := true}), (1, {}),
  (1, {button := true}), (1, {}), (1, {button := true}), (10, {}), (1, {up := true}),
  (1, {togLeft := true, down := true}), (1, {}), (1, {togLeft := true}), (33, {}), (9, {down := true}), (21, {}),
  (6, {down := true}), (1, {}), (8, {down := true}), (1, {}), (1, {down := true}),
  (1, {togLeft := true, down := true}), (1, {}), (1, {togLeft := true}), (33, {}), (13, {down := true}), (33, {}),
  (1, {down := true}), (1, {togLeft := true}), (1, {}), (1, {togLeft := true}), (33, {}), (8, {down := true}),
  (22, {}), (4, {down := true}), (8, {}), (1, {down := true}), (1, {}), (1, {down := true}), (1, {}),
  (1, {down := true}), (1, {togLeft := true, down := true}), (1, {}), (1, {togLeft := true}), (33, {}),
  (14, {down := true}), (32, {}), (1, {down := true}), (1, {togLeft := true, down := true}), (1, {}),
  (1, {togLeft := true}), (33, {}), (5, {down := true}), (1, {}), (1, {down := true}), (23, {}), (2, {down := true}),
  (6, {}), (1, {down := true}), (1, {}), (1, {down := true}), (1, {}), (1, {down := true}), (1, {}),
  (1, {down := true}), (1, {}), (1, {down := true}), (1, {togLeft := true, down := true}), (1, {}),
  (1, {togLeft := true}), (33, {}), (13, {down := true}), (33, {}), (1, {down := true}), (1, {togLeft := true}),
  (1, {}), (1, {togLeft := true}), (33, {}), (8, {down := true}), (22, {}), (4, {down := true}), (8, {}),
  (1, {down := true}), (1, {}), (1, {down := true}), (1, {}), (1, {down := true}),
  (1, {togLeft := true, down := true}), (1, {}), (1, {togLeft := true}), (33, {}), (11, {down := true}), (35, {}),
  (1, {down := true}), (1, {togLeft := true}), (1, {}), (1, {togLeft := true})]

theorem short913_length : short913.length = 834 := by decide +kernel

end Barn
