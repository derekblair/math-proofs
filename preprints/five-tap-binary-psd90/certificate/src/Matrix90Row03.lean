import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols03 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast03_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 3 j)) = true := by decide
theorem rowFast03_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 3 j)) = true := by decide
theorem rowFast03_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 3 j)) = true := by decide
theorem rowFast03_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 3 j)) = true := by decide
theorem rowFast03_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 3 j)) = true := by decide
theorem rowFast03_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 3 j)) = true := by decide
theorem rowFast03_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 3 j)) = true := by decide
theorem rowFast03_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 3 j)) = true := by decide
theorem rowFast03_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 3 j)) = true := by decide
theorem rowFast03_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 3 j)) = true := by decide
theorem rowFast03_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 3 j)) = true := by decide
theorem rowFast03_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 3 j)) = true := by decide
theorem rowFast03_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 3 j)) = true := by decide
theorem rowFast03_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 3 j)) = true := by decide
theorem rowFast03_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 3 j)) = true := by decide
theorem rowFast03_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 3 j)) = true := by decide
theorem rowFast03_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 3 j)) = true := by decide
theorem rowFast03_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 3 j)) = true := by decide
theorem rowFast03 : (List.finRange 90).all (fun j=>decide (resOK 3 j)) = true := by
  have he : List.finRange 90 = rowCols03 := by decide
  rw [he]
  simp only [rowCols03,List.all_append,rowFast03_00,rowFast03_01,rowFast03_02,rowFast03_03,rowFast03_04,rowFast03_05,rowFast03_06,rowFast03_07,rowFast03_08,rowFast03_09,rowFast03_10,rowFast03_11,rowFast03_12,rowFast03_13,rowFast03_14,rowFast03_15,rowFast03_16,rowFast03_17,Bool.and_self]
theorem rowResidual03 : ∀ j : Fin 90,|scale*q 3 j-(∑ b : Fin 90,U 3 b*U j b)-(if (3:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 3 j (of_decide_eq_true (List.all_eq_true.mp rowFast03 j (List.mem_finRange j)))
theorem rowSym03 : ∀ j : Fin 90,q 3 j=q j 3 := by decide
theorem rowDiff03 : ∀ (j : Fin 90) (v : Fin 5),diff (g (3,j)) v=W 3 v-W j v := by decide
theorem rowCoverage03 : ∀ j : Fin 90,(3,j)∈members (g (3,j)) := by decide
#print axioms rowResidual03
#print axioms rowSym03
#print axioms rowDiff03
#print axioms rowCoverage03
end Stencil90
