import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols89 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast89_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 89 j)) = true := by decide
theorem rowFast89_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 89 j)) = true := by decide
theorem rowFast89_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 89 j)) = true := by decide
theorem rowFast89_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 89 j)) = true := by decide
theorem rowFast89_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 89 j)) = true := by decide
theorem rowFast89_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 89 j)) = true := by decide
theorem rowFast89_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 89 j)) = true := by decide
theorem rowFast89_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 89 j)) = true := by decide
theorem rowFast89_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 89 j)) = true := by decide
theorem rowFast89_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 89 j)) = true := by decide
theorem rowFast89_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 89 j)) = true := by decide
theorem rowFast89_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 89 j)) = true := by decide
theorem rowFast89_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 89 j)) = true := by decide
theorem rowFast89_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 89 j)) = true := by decide
theorem rowFast89_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 89 j)) = true := by decide
theorem rowFast89_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 89 j)) = true := by decide
theorem rowFast89_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 89 j)) = true := by decide
theorem rowFast89_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 89 j)) = true := by decide
theorem rowFast89 : (List.finRange 90).all (fun j=>decide (resOK 89 j)) = true := by
  have he : List.finRange 90 = rowCols89 := by decide
  rw [he]
  simp only [rowCols89,List.all_append,rowFast89_00,rowFast89_01,rowFast89_02,rowFast89_03,rowFast89_04,rowFast89_05,rowFast89_06,rowFast89_07,rowFast89_08,rowFast89_09,rowFast89_10,rowFast89_11,rowFast89_12,rowFast89_13,rowFast89_14,rowFast89_15,rowFast89_16,rowFast89_17,Bool.and_self]
theorem rowResidual89 : ∀ j : Fin 90,|scale*q 89 j-(∑ b : Fin 90,U 89 b*U j b)-(if (89:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 89 j (of_decide_eq_true (List.all_eq_true.mp rowFast89 j (List.mem_finRange j)))
theorem rowSym89 : ∀ j : Fin 90,q 89 j=q j 89 := by decide
theorem rowDiff89 : ∀ (j : Fin 90) (v : Fin 5),diff (g (89,j)) v=W 89 v-W j v := by decide
theorem rowCoverage89 : ∀ j : Fin 90,(89,j)∈members (g (89,j)) := by decide
#print axioms rowResidual89
#print axioms rowSym89
#print axioms rowDiff89
#print axioms rowCoverage89
end Stencil90
