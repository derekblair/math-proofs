import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols66 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast66_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 66 j)) = true := by decide
theorem rowFast66_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 66 j)) = true := by decide
theorem rowFast66_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 66 j)) = true := by decide
theorem rowFast66_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 66 j)) = true := by decide
theorem rowFast66_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 66 j)) = true := by decide
theorem rowFast66_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 66 j)) = true := by decide
theorem rowFast66_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 66 j)) = true := by decide
theorem rowFast66_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 66 j)) = true := by decide
theorem rowFast66_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 66 j)) = true := by decide
theorem rowFast66_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 66 j)) = true := by decide
theorem rowFast66_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 66 j)) = true := by decide
theorem rowFast66_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 66 j)) = true := by decide
theorem rowFast66_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 66 j)) = true := by decide
theorem rowFast66_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 66 j)) = true := by decide
theorem rowFast66_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 66 j)) = true := by decide
theorem rowFast66_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 66 j)) = true := by decide
theorem rowFast66_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 66 j)) = true := by decide
theorem rowFast66_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 66 j)) = true := by decide
theorem rowFast66 : (List.finRange 90).all (fun j=>decide (resOK 66 j)) = true := by
  have he : List.finRange 90 = rowCols66 := by decide
  rw [he]
  simp only [rowCols66,List.all_append,rowFast66_00,rowFast66_01,rowFast66_02,rowFast66_03,rowFast66_04,rowFast66_05,rowFast66_06,rowFast66_07,rowFast66_08,rowFast66_09,rowFast66_10,rowFast66_11,rowFast66_12,rowFast66_13,rowFast66_14,rowFast66_15,rowFast66_16,rowFast66_17,Bool.and_self]
theorem rowResidual66 : ∀ j : Fin 90,|scale*q 66 j-(∑ b : Fin 90,U 66 b*U j b)-(if (66:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 66 j (of_decide_eq_true (List.all_eq_true.mp rowFast66 j (List.mem_finRange j)))
theorem rowSym66 : ∀ j : Fin 90,q 66 j=q j 66 := by decide
theorem rowDiff66 : ∀ (j : Fin 90) (v : Fin 5),diff (g (66,j)) v=W 66 v-W j v := by decide
theorem rowCoverage66 : ∀ j : Fin 90,(66,j)∈members (g (66,j)) := by decide
#print axioms rowResidual66
#print axioms rowSym66
#print axioms rowDiff66
#print axioms rowCoverage66
end Stencil90
