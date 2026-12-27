import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols36 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast36_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 36 j)) = true := by decide
theorem rowFast36_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 36 j)) = true := by decide
theorem rowFast36_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 36 j)) = true := by decide
theorem rowFast36_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 36 j)) = true := by decide
theorem rowFast36_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 36 j)) = true := by decide
theorem rowFast36_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 36 j)) = true := by decide
theorem rowFast36_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 36 j)) = true := by decide
theorem rowFast36_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 36 j)) = true := by decide
theorem rowFast36_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 36 j)) = true := by decide
theorem rowFast36_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 36 j)) = true := by decide
theorem rowFast36_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 36 j)) = true := by decide
theorem rowFast36_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 36 j)) = true := by decide
theorem rowFast36_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 36 j)) = true := by decide
theorem rowFast36_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 36 j)) = true := by decide
theorem rowFast36_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 36 j)) = true := by decide
theorem rowFast36_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 36 j)) = true := by decide
theorem rowFast36_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 36 j)) = true := by decide
theorem rowFast36_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 36 j)) = true := by decide
theorem rowFast36 : (List.finRange 90).all (fun j=>decide (resOK 36 j)) = true := by
  have he : List.finRange 90 = rowCols36 := by decide
  rw [he]
  simp only [rowCols36,List.all_append,rowFast36_00,rowFast36_01,rowFast36_02,rowFast36_03,rowFast36_04,rowFast36_05,rowFast36_06,rowFast36_07,rowFast36_08,rowFast36_09,rowFast36_10,rowFast36_11,rowFast36_12,rowFast36_13,rowFast36_14,rowFast36_15,rowFast36_16,rowFast36_17,Bool.and_self]
theorem rowResidual36 : ∀ j : Fin 90,|scale*q 36 j-(∑ b : Fin 90,U 36 b*U j b)-(if (36:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 36 j (of_decide_eq_true (List.all_eq_true.mp rowFast36 j (List.mem_finRange j)))
theorem rowSym36 : ∀ j : Fin 90,q 36 j=q j 36 := by decide
theorem rowDiff36 : ∀ (j : Fin 90) (v : Fin 5),diff (g (36,j)) v=W 36 v-W j v := by decide
theorem rowCoverage36 : ∀ j : Fin 90,(36,j)∈members (g (36,j)) := by decide
#print axioms rowResidual36
#print axioms rowSym36
#print axioms rowDiff36
#print axioms rowCoverage36
end Stencil90
