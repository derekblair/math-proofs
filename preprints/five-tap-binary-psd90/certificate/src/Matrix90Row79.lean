import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols79 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast79_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 79 j)) = true := by decide
theorem rowFast79_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 79 j)) = true := by decide
theorem rowFast79_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 79 j)) = true := by decide
theorem rowFast79_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 79 j)) = true := by decide
theorem rowFast79_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 79 j)) = true := by decide
theorem rowFast79_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 79 j)) = true := by decide
theorem rowFast79_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 79 j)) = true := by decide
theorem rowFast79_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 79 j)) = true := by decide
theorem rowFast79_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 79 j)) = true := by decide
theorem rowFast79_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 79 j)) = true := by decide
theorem rowFast79_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 79 j)) = true := by decide
theorem rowFast79_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 79 j)) = true := by decide
theorem rowFast79_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 79 j)) = true := by decide
theorem rowFast79_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 79 j)) = true := by decide
theorem rowFast79_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 79 j)) = true := by decide
theorem rowFast79_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 79 j)) = true := by decide
theorem rowFast79_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 79 j)) = true := by decide
theorem rowFast79_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 79 j)) = true := by decide
theorem rowFast79 : (List.finRange 90).all (fun j=>decide (resOK 79 j)) = true := by
  have he : List.finRange 90 = rowCols79 := by decide
  rw [he]
  simp only [rowCols79,List.all_append,rowFast79_00,rowFast79_01,rowFast79_02,rowFast79_03,rowFast79_04,rowFast79_05,rowFast79_06,rowFast79_07,rowFast79_08,rowFast79_09,rowFast79_10,rowFast79_11,rowFast79_12,rowFast79_13,rowFast79_14,rowFast79_15,rowFast79_16,rowFast79_17,Bool.and_self]
theorem rowResidual79 : ∀ j : Fin 90,|scale*q 79 j-(∑ b : Fin 90,U 79 b*U j b)-(if (79:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 79 j (of_decide_eq_true (List.all_eq_true.mp rowFast79 j (List.mem_finRange j)))
theorem rowSym79 : ∀ j : Fin 90,q 79 j=q j 79 := by decide
theorem rowDiff79 : ∀ (j : Fin 90) (v : Fin 5),diff (g (79,j)) v=W 79 v-W j v := by decide
theorem rowCoverage79 : ∀ j : Fin 90,(79,j)∈members (g (79,j)) := by decide
#print axioms rowResidual79
#print axioms rowSym79
#print axioms rowDiff79
#print axioms rowCoverage79
end Stencil90
