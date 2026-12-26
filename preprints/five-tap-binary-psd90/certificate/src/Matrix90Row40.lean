import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols40 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast40_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 40 j)) = true := by decide
theorem rowFast40_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 40 j)) = true := by decide
theorem rowFast40_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 40 j)) = true := by decide
theorem rowFast40_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 40 j)) = true := by decide
theorem rowFast40_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 40 j)) = true := by decide
theorem rowFast40_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 40 j)) = true := by decide
theorem rowFast40_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 40 j)) = true := by decide
theorem rowFast40_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 40 j)) = true := by decide
theorem rowFast40_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 40 j)) = true := by decide
theorem rowFast40_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 40 j)) = true := by decide
theorem rowFast40_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 40 j)) = true := by decide
theorem rowFast40_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 40 j)) = true := by decide
theorem rowFast40_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 40 j)) = true := by decide
theorem rowFast40_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 40 j)) = true := by decide
theorem rowFast40_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 40 j)) = true := by decide
theorem rowFast40_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 40 j)) = true := by decide
theorem rowFast40_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 40 j)) = true := by decide
theorem rowFast40_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 40 j)) = true := by decide
theorem rowFast40 : (List.finRange 90).all (fun j=>decide (resOK 40 j)) = true := by
  have he : List.finRange 90 = rowCols40 := by decide
  rw [he]
  simp only [rowCols40,List.all_append,rowFast40_00,rowFast40_01,rowFast40_02,rowFast40_03,rowFast40_04,rowFast40_05,rowFast40_06,rowFast40_07,rowFast40_08,rowFast40_09,rowFast40_10,rowFast40_11,rowFast40_12,rowFast40_13,rowFast40_14,rowFast40_15,rowFast40_16,rowFast40_17,Bool.and_self]
theorem rowResidual40 : ∀ j : Fin 90,|scale*q 40 j-(∑ b : Fin 90,U 40 b*U j b)-(if (40:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 40 j (of_decide_eq_true (List.all_eq_true.mp rowFast40 j (List.mem_finRange j)))
theorem rowSym40 : ∀ j : Fin 90,q 40 j=q j 40 := by decide
theorem rowDiff40 : ∀ (j : Fin 90) (v : Fin 5),diff (g (40,j)) v=W 40 v-W j v := by decide
theorem rowCoverage40 : ∀ j : Fin 90,(40,j)∈members (g (40,j)) := by decide
#print axioms rowResidual40
#print axioms rowSym40
#print axioms rowDiff40
#print axioms rowCoverage40
end Stencil90
