import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols49 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast49_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 49 j)) = true := by decide
theorem rowFast49_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 49 j)) = true := by decide
theorem rowFast49_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 49 j)) = true := by decide
theorem rowFast49_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 49 j)) = true := by decide
theorem rowFast49_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 49 j)) = true := by decide
theorem rowFast49_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 49 j)) = true := by decide
theorem rowFast49_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 49 j)) = true := by decide
theorem rowFast49_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 49 j)) = true := by decide
theorem rowFast49_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 49 j)) = true := by decide
theorem rowFast49_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 49 j)) = true := by decide
theorem rowFast49_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 49 j)) = true := by decide
theorem rowFast49_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 49 j)) = true := by decide
theorem rowFast49_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 49 j)) = true := by decide
theorem rowFast49_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 49 j)) = true := by decide
theorem rowFast49_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 49 j)) = true := by decide
theorem rowFast49_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 49 j)) = true := by decide
theorem rowFast49_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 49 j)) = true := by decide
theorem rowFast49_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 49 j)) = true := by decide
theorem rowFast49 : (List.finRange 90).all (fun j=>decide (resOK 49 j)) = true := by
  have he : List.finRange 90 = rowCols49 := by decide
  rw [he]
  simp only [rowCols49,List.all_append,rowFast49_00,rowFast49_01,rowFast49_02,rowFast49_03,rowFast49_04,rowFast49_05,rowFast49_06,rowFast49_07,rowFast49_08,rowFast49_09,rowFast49_10,rowFast49_11,rowFast49_12,rowFast49_13,rowFast49_14,rowFast49_15,rowFast49_16,rowFast49_17,Bool.and_self]
theorem rowResidual49 : ∀ j : Fin 90,|scale*q 49 j-(∑ b : Fin 90,U 49 b*U j b)-(if (49:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 49 j (of_decide_eq_true (List.all_eq_true.mp rowFast49 j (List.mem_finRange j)))
theorem rowSym49 : ∀ j : Fin 90,q 49 j=q j 49 := by decide
theorem rowDiff49 : ∀ (j : Fin 90) (v : Fin 5),diff (g (49,j)) v=W 49 v-W j v := by decide
theorem rowCoverage49 : ∀ j : Fin 90,(49,j)∈members (g (49,j)) := by decide
#print axioms rowResidual49
#print axioms rowSym49
#print axioms rowDiff49
#print axioms rowCoverage49
end Stencil90
