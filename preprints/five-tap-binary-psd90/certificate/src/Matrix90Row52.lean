import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols52 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast52_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 52 j)) = true := by decide
theorem rowFast52_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 52 j)) = true := by decide
theorem rowFast52_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 52 j)) = true := by decide
theorem rowFast52_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 52 j)) = true := by decide
theorem rowFast52_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 52 j)) = true := by decide
theorem rowFast52_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 52 j)) = true := by decide
theorem rowFast52_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 52 j)) = true := by decide
theorem rowFast52_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 52 j)) = true := by decide
theorem rowFast52_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 52 j)) = true := by decide
theorem rowFast52_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 52 j)) = true := by decide
theorem rowFast52_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 52 j)) = true := by decide
theorem rowFast52_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 52 j)) = true := by decide
theorem rowFast52_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 52 j)) = true := by decide
theorem rowFast52_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 52 j)) = true := by decide
theorem rowFast52_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 52 j)) = true := by decide
theorem rowFast52_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 52 j)) = true := by decide
theorem rowFast52_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 52 j)) = true := by decide
theorem rowFast52_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 52 j)) = true := by decide
theorem rowFast52 : (List.finRange 90).all (fun j=>decide (resOK 52 j)) = true := by
  have he : List.finRange 90 = rowCols52 := by decide
  rw [he]
  simp only [rowCols52,List.all_append,rowFast52_00,rowFast52_01,rowFast52_02,rowFast52_03,rowFast52_04,rowFast52_05,rowFast52_06,rowFast52_07,rowFast52_08,rowFast52_09,rowFast52_10,rowFast52_11,rowFast52_12,rowFast52_13,rowFast52_14,rowFast52_15,rowFast52_16,rowFast52_17,Bool.and_self]
theorem rowResidual52 : ∀ j : Fin 90,|scale*q 52 j-(∑ b : Fin 90,U 52 b*U j b)-(if (52:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 52 j (of_decide_eq_true (List.all_eq_true.mp rowFast52 j (List.mem_finRange j)))
theorem rowSym52 : ∀ j : Fin 90,q 52 j=q j 52 := by decide
theorem rowDiff52 : ∀ (j : Fin 90) (v : Fin 5),diff (g (52,j)) v=W 52 v-W j v := by decide
theorem rowCoverage52 : ∀ j : Fin 90,(52,j)∈members (g (52,j)) := by decide
#print axioms rowResidual52
#print axioms rowSym52
#print axioms rowDiff52
#print axioms rowCoverage52
end Stencil90
