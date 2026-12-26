import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols33 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast33_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 33 j)) = true := by decide
theorem rowFast33_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 33 j)) = true := by decide
theorem rowFast33_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 33 j)) = true := by decide
theorem rowFast33_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 33 j)) = true := by decide
theorem rowFast33_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 33 j)) = true := by decide
theorem rowFast33_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 33 j)) = true := by decide
theorem rowFast33_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 33 j)) = true := by decide
theorem rowFast33_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 33 j)) = true := by decide
theorem rowFast33_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 33 j)) = true := by decide
theorem rowFast33_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 33 j)) = true := by decide
theorem rowFast33_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 33 j)) = true := by decide
theorem rowFast33_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 33 j)) = true := by decide
theorem rowFast33_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 33 j)) = true := by decide
theorem rowFast33_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 33 j)) = true := by decide
theorem rowFast33_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 33 j)) = true := by decide
theorem rowFast33_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 33 j)) = true := by decide
theorem rowFast33_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 33 j)) = true := by decide
theorem rowFast33_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 33 j)) = true := by decide
theorem rowFast33 : (List.finRange 90).all (fun j=>decide (resOK 33 j)) = true := by
  have he : List.finRange 90 = rowCols33 := by decide
  rw [he]
  simp only [rowCols33,List.all_append,rowFast33_00,rowFast33_01,rowFast33_02,rowFast33_03,rowFast33_04,rowFast33_05,rowFast33_06,rowFast33_07,rowFast33_08,rowFast33_09,rowFast33_10,rowFast33_11,rowFast33_12,rowFast33_13,rowFast33_14,rowFast33_15,rowFast33_16,rowFast33_17,Bool.and_self]
theorem rowResidual33 : ∀ j : Fin 90,|scale*q 33 j-(∑ b : Fin 90,U 33 b*U j b)-(if (33:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 33 j (of_decide_eq_true (List.all_eq_true.mp rowFast33 j (List.mem_finRange j)))
theorem rowSym33 : ∀ j : Fin 90,q 33 j=q j 33 := by decide
theorem rowDiff33 : ∀ (j : Fin 90) (v : Fin 5),diff (g (33,j)) v=W 33 v-W j v := by decide
theorem rowCoverage33 : ∀ j : Fin 90,(33,j)∈members (g (33,j)) := by decide
#print axioms rowResidual33
#print axioms rowSym33
#print axioms rowDiff33
#print axioms rowCoverage33
end Stencil90
