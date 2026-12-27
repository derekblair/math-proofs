import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols54 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast54_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 54 j)) = true := by decide
theorem rowFast54_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 54 j)) = true := by decide
theorem rowFast54_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 54 j)) = true := by decide
theorem rowFast54_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 54 j)) = true := by decide
theorem rowFast54_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 54 j)) = true := by decide
theorem rowFast54_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 54 j)) = true := by decide
theorem rowFast54_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 54 j)) = true := by decide
theorem rowFast54_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 54 j)) = true := by decide
theorem rowFast54_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 54 j)) = true := by decide
theorem rowFast54_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 54 j)) = true := by decide
theorem rowFast54_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 54 j)) = true := by decide
theorem rowFast54_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 54 j)) = true := by decide
theorem rowFast54_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 54 j)) = true := by decide
theorem rowFast54_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 54 j)) = true := by decide
theorem rowFast54_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 54 j)) = true := by decide
theorem rowFast54_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 54 j)) = true := by decide
theorem rowFast54_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 54 j)) = true := by decide
theorem rowFast54_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 54 j)) = true := by decide
theorem rowFast54 : (List.finRange 90).all (fun j=>decide (resOK 54 j)) = true := by
  have he : List.finRange 90 = rowCols54 := by decide
  rw [he]
  simp only [rowCols54,List.all_append,rowFast54_00,rowFast54_01,rowFast54_02,rowFast54_03,rowFast54_04,rowFast54_05,rowFast54_06,rowFast54_07,rowFast54_08,rowFast54_09,rowFast54_10,rowFast54_11,rowFast54_12,rowFast54_13,rowFast54_14,rowFast54_15,rowFast54_16,rowFast54_17,Bool.and_self]
theorem rowResidual54 : ∀ j : Fin 90,|scale*q 54 j-(∑ b : Fin 90,U 54 b*U j b)-(if (54:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 54 j (of_decide_eq_true (List.all_eq_true.mp rowFast54 j (List.mem_finRange j)))
theorem rowSym54 : ∀ j : Fin 90,q 54 j=q j 54 := by decide
theorem rowDiff54 : ∀ (j : Fin 90) (v : Fin 5),diff (g (54,j)) v=W 54 v-W j v := by decide
theorem rowCoverage54 : ∀ j : Fin 90,(54,j)∈members (g (54,j)) := by decide
#print axioms rowResidual54
#print axioms rowSym54
#print axioms rowDiff54
#print axioms rowCoverage54
end Stencil90
