import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols56 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast56_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 56 j)) = true := by decide
theorem rowFast56_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 56 j)) = true := by decide
theorem rowFast56_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 56 j)) = true := by decide
theorem rowFast56_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 56 j)) = true := by decide
theorem rowFast56_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 56 j)) = true := by decide
theorem rowFast56_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 56 j)) = true := by decide
theorem rowFast56_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 56 j)) = true := by decide
theorem rowFast56_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 56 j)) = true := by decide
theorem rowFast56_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 56 j)) = true := by decide
theorem rowFast56_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 56 j)) = true := by decide
theorem rowFast56_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 56 j)) = true := by decide
theorem rowFast56_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 56 j)) = true := by decide
theorem rowFast56_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 56 j)) = true := by decide
theorem rowFast56_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 56 j)) = true := by decide
theorem rowFast56_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 56 j)) = true := by decide
theorem rowFast56_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 56 j)) = true := by decide
theorem rowFast56_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 56 j)) = true := by decide
theorem rowFast56_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 56 j)) = true := by decide
theorem rowFast56 : (List.finRange 90).all (fun j=>decide (resOK 56 j)) = true := by
  have he : List.finRange 90 = rowCols56 := by decide
  rw [he]
  simp only [rowCols56,List.all_append,rowFast56_00,rowFast56_01,rowFast56_02,rowFast56_03,rowFast56_04,rowFast56_05,rowFast56_06,rowFast56_07,rowFast56_08,rowFast56_09,rowFast56_10,rowFast56_11,rowFast56_12,rowFast56_13,rowFast56_14,rowFast56_15,rowFast56_16,rowFast56_17,Bool.and_self]
theorem rowResidual56 : ∀ j : Fin 90,|scale*q 56 j-(∑ b : Fin 90,U 56 b*U j b)-(if (56:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 56 j (of_decide_eq_true (List.all_eq_true.mp rowFast56 j (List.mem_finRange j)))
theorem rowSym56 : ∀ j : Fin 90,q 56 j=q j 56 := by decide
theorem rowDiff56 : ∀ (j : Fin 90) (v : Fin 5),diff (g (56,j)) v=W 56 v-W j v := by decide
theorem rowCoverage56 : ∀ j : Fin 90,(56,j)∈members (g (56,j)) := by decide
#print axioms rowResidual56
#print axioms rowSym56
#print axioms rowDiff56
#print axioms rowCoverage56
end Stencil90
