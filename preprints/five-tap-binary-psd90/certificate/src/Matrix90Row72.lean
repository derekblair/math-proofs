import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols72 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast72_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 72 j)) = true := by decide
theorem rowFast72_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 72 j)) = true := by decide
theorem rowFast72_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 72 j)) = true := by decide
theorem rowFast72_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 72 j)) = true := by decide
theorem rowFast72_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 72 j)) = true := by decide
theorem rowFast72_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 72 j)) = true := by decide
theorem rowFast72_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 72 j)) = true := by decide
theorem rowFast72_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 72 j)) = true := by decide
theorem rowFast72_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 72 j)) = true := by decide
theorem rowFast72_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 72 j)) = true := by decide
theorem rowFast72_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 72 j)) = true := by decide
theorem rowFast72_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 72 j)) = true := by decide
theorem rowFast72_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 72 j)) = true := by decide
theorem rowFast72_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 72 j)) = true := by decide
theorem rowFast72_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 72 j)) = true := by decide
theorem rowFast72_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 72 j)) = true := by decide
theorem rowFast72_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 72 j)) = true := by decide
theorem rowFast72_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 72 j)) = true := by decide
theorem rowFast72 : (List.finRange 90).all (fun j=>decide (resOK 72 j)) = true := by
  have he : List.finRange 90 = rowCols72 := by decide
  rw [he]
  simp only [rowCols72,List.all_append,rowFast72_00,rowFast72_01,rowFast72_02,rowFast72_03,rowFast72_04,rowFast72_05,rowFast72_06,rowFast72_07,rowFast72_08,rowFast72_09,rowFast72_10,rowFast72_11,rowFast72_12,rowFast72_13,rowFast72_14,rowFast72_15,rowFast72_16,rowFast72_17,Bool.and_self]
theorem rowResidual72 : ∀ j : Fin 90,|scale*q 72 j-(∑ b : Fin 90,U 72 b*U j b)-(if (72:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 72 j (of_decide_eq_true (List.all_eq_true.mp rowFast72 j (List.mem_finRange j)))
theorem rowSym72 : ∀ j : Fin 90,q 72 j=q j 72 := by decide
theorem rowDiff72 : ∀ (j : Fin 90) (v : Fin 5),diff (g (72,j)) v=W 72 v-W j v := by decide
theorem rowCoverage72 : ∀ j : Fin 90,(72,j)∈members (g (72,j)) := by decide
#print axioms rowResidual72
#print axioms rowSym72
#print axioms rowDiff72
#print axioms rowCoverage72
end Stencil90
