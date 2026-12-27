import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols31 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast31_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 31 j)) = true := by decide
theorem rowFast31_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 31 j)) = true := by decide
theorem rowFast31_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 31 j)) = true := by decide
theorem rowFast31_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 31 j)) = true := by decide
theorem rowFast31_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 31 j)) = true := by decide
theorem rowFast31_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 31 j)) = true := by decide
theorem rowFast31_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 31 j)) = true := by decide
theorem rowFast31_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 31 j)) = true := by decide
theorem rowFast31_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 31 j)) = true := by decide
theorem rowFast31_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 31 j)) = true := by decide
theorem rowFast31_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 31 j)) = true := by decide
theorem rowFast31_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 31 j)) = true := by decide
theorem rowFast31_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 31 j)) = true := by decide
theorem rowFast31_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 31 j)) = true := by decide
theorem rowFast31_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 31 j)) = true := by decide
theorem rowFast31_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 31 j)) = true := by decide
theorem rowFast31_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 31 j)) = true := by decide
theorem rowFast31_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 31 j)) = true := by decide
theorem rowFast31 : (List.finRange 90).all (fun j=>decide (resOK 31 j)) = true := by
  have he : List.finRange 90 = rowCols31 := by decide
  rw [he]
  simp only [rowCols31,List.all_append,rowFast31_00,rowFast31_01,rowFast31_02,rowFast31_03,rowFast31_04,rowFast31_05,rowFast31_06,rowFast31_07,rowFast31_08,rowFast31_09,rowFast31_10,rowFast31_11,rowFast31_12,rowFast31_13,rowFast31_14,rowFast31_15,rowFast31_16,rowFast31_17,Bool.and_self]
theorem rowResidual31 : ∀ j : Fin 90,|scale*q 31 j-(∑ b : Fin 90,U 31 b*U j b)-(if (31:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 31 j (of_decide_eq_true (List.all_eq_true.mp rowFast31 j (List.mem_finRange j)))
theorem rowSym31 : ∀ j : Fin 90,q 31 j=q j 31 := by decide
theorem rowDiff31 : ∀ (j : Fin 90) (v : Fin 5),diff (g (31,j)) v=W 31 v-W j v := by decide
theorem rowCoverage31 : ∀ j : Fin 90,(31,j)∈members (g (31,j)) := by decide
#print axioms rowResidual31
#print axioms rowSym31
#print axioms rowDiff31
#print axioms rowCoverage31
end Stencil90
