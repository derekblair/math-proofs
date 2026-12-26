import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols23 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast23_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 23 j)) = true := by decide
theorem rowFast23_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 23 j)) = true := by decide
theorem rowFast23_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 23 j)) = true := by decide
theorem rowFast23_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 23 j)) = true := by decide
theorem rowFast23_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 23 j)) = true := by decide
theorem rowFast23_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 23 j)) = true := by decide
theorem rowFast23_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 23 j)) = true := by decide
theorem rowFast23_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 23 j)) = true := by decide
theorem rowFast23_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 23 j)) = true := by decide
theorem rowFast23_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 23 j)) = true := by decide
theorem rowFast23_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 23 j)) = true := by decide
theorem rowFast23_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 23 j)) = true := by decide
theorem rowFast23_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 23 j)) = true := by decide
theorem rowFast23_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 23 j)) = true := by decide
theorem rowFast23_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 23 j)) = true := by decide
theorem rowFast23_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 23 j)) = true := by decide
theorem rowFast23_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 23 j)) = true := by decide
theorem rowFast23_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 23 j)) = true := by decide
theorem rowFast23 : (List.finRange 90).all (fun j=>decide (resOK 23 j)) = true := by
  have he : List.finRange 90 = rowCols23 := by decide
  rw [he]
  simp only [rowCols23,List.all_append,rowFast23_00,rowFast23_01,rowFast23_02,rowFast23_03,rowFast23_04,rowFast23_05,rowFast23_06,rowFast23_07,rowFast23_08,rowFast23_09,rowFast23_10,rowFast23_11,rowFast23_12,rowFast23_13,rowFast23_14,rowFast23_15,rowFast23_16,rowFast23_17,Bool.and_self]
theorem rowResidual23 : ∀ j : Fin 90,|scale*q 23 j-(∑ b : Fin 90,U 23 b*U j b)-(if (23:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 23 j (of_decide_eq_true (List.all_eq_true.mp rowFast23 j (List.mem_finRange j)))
theorem rowSym23 : ∀ j : Fin 90,q 23 j=q j 23 := by decide
theorem rowDiff23 : ∀ (j : Fin 90) (v : Fin 5),diff (g (23,j)) v=W 23 v-W j v := by decide
theorem rowCoverage23 : ∀ j : Fin 90,(23,j)∈members (g (23,j)) := by decide
#print axioms rowResidual23
#print axioms rowSym23
#print axioms rowDiff23
#print axioms rowCoverage23
end Stencil90
