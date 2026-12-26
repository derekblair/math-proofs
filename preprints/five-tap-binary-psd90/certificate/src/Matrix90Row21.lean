import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols21 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast21_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 21 j)) = true := by decide
theorem rowFast21_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 21 j)) = true := by decide
theorem rowFast21_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 21 j)) = true := by decide
theorem rowFast21_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 21 j)) = true := by decide
theorem rowFast21_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 21 j)) = true := by decide
theorem rowFast21_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 21 j)) = true := by decide
theorem rowFast21_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 21 j)) = true := by decide
theorem rowFast21_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 21 j)) = true := by decide
theorem rowFast21_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 21 j)) = true := by decide
theorem rowFast21_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 21 j)) = true := by decide
theorem rowFast21_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 21 j)) = true := by decide
theorem rowFast21_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 21 j)) = true := by decide
theorem rowFast21_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 21 j)) = true := by decide
theorem rowFast21_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 21 j)) = true := by decide
theorem rowFast21_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 21 j)) = true := by decide
theorem rowFast21_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 21 j)) = true := by decide
theorem rowFast21_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 21 j)) = true := by decide
theorem rowFast21_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 21 j)) = true := by decide
theorem rowFast21 : (List.finRange 90).all (fun j=>decide (resOK 21 j)) = true := by
  have he : List.finRange 90 = rowCols21 := by decide
  rw [he]
  simp only [rowCols21,List.all_append,rowFast21_00,rowFast21_01,rowFast21_02,rowFast21_03,rowFast21_04,rowFast21_05,rowFast21_06,rowFast21_07,rowFast21_08,rowFast21_09,rowFast21_10,rowFast21_11,rowFast21_12,rowFast21_13,rowFast21_14,rowFast21_15,rowFast21_16,rowFast21_17,Bool.and_self]
theorem rowResidual21 : ∀ j : Fin 90,|scale*q 21 j-(∑ b : Fin 90,U 21 b*U j b)-(if (21:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 21 j (of_decide_eq_true (List.all_eq_true.mp rowFast21 j (List.mem_finRange j)))
theorem rowSym21 : ∀ j : Fin 90,q 21 j=q j 21 := by decide
theorem rowDiff21 : ∀ (j : Fin 90) (v : Fin 5),diff (g (21,j)) v=W 21 v-W j v := by decide
theorem rowCoverage21 : ∀ j : Fin 90,(21,j)∈members (g (21,j)) := by decide
#print axioms rowResidual21
#print axioms rowSym21
#print axioms rowDiff21
#print axioms rowCoverage21
end Stencil90
