import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols85 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast85_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 85 j)) = true := by decide
theorem rowFast85_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 85 j)) = true := by decide
theorem rowFast85_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 85 j)) = true := by decide
theorem rowFast85_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 85 j)) = true := by decide
theorem rowFast85_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 85 j)) = true := by decide
theorem rowFast85_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 85 j)) = true := by decide
theorem rowFast85_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 85 j)) = true := by decide
theorem rowFast85_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 85 j)) = true := by decide
theorem rowFast85_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 85 j)) = true := by decide
theorem rowFast85_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 85 j)) = true := by decide
theorem rowFast85_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 85 j)) = true := by decide
theorem rowFast85_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 85 j)) = true := by decide
theorem rowFast85_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 85 j)) = true := by decide
theorem rowFast85_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 85 j)) = true := by decide
theorem rowFast85_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 85 j)) = true := by decide
theorem rowFast85_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 85 j)) = true := by decide
theorem rowFast85_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 85 j)) = true := by decide
theorem rowFast85_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 85 j)) = true := by decide
theorem rowFast85 : (List.finRange 90).all (fun j=>decide (resOK 85 j)) = true := by
  have he : List.finRange 90 = rowCols85 := by decide
  rw [he]
  simp only [rowCols85,List.all_append,rowFast85_00,rowFast85_01,rowFast85_02,rowFast85_03,rowFast85_04,rowFast85_05,rowFast85_06,rowFast85_07,rowFast85_08,rowFast85_09,rowFast85_10,rowFast85_11,rowFast85_12,rowFast85_13,rowFast85_14,rowFast85_15,rowFast85_16,rowFast85_17,Bool.and_self]
theorem rowResidual85 : ∀ j : Fin 90,|scale*q 85 j-(∑ b : Fin 90,U 85 b*U j b)-(if (85:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 85 j (of_decide_eq_true (List.all_eq_true.mp rowFast85 j (List.mem_finRange j)))
theorem rowSym85 : ∀ j : Fin 90,q 85 j=q j 85 := by decide
theorem rowDiff85 : ∀ (j : Fin 90) (v : Fin 5),diff (g (85,j)) v=W 85 v-W j v := by decide
theorem rowCoverage85 : ∀ j : Fin 90,(85,j)∈members (g (85,j)) := by decide
#print axioms rowResidual85
#print axioms rowSym85
#print axioms rowDiff85
#print axioms rowCoverage85
end Stencil90
