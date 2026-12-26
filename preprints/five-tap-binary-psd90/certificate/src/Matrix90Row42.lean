import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols42 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast42_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 42 j)) = true := by decide
theorem rowFast42_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 42 j)) = true := by decide
theorem rowFast42_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 42 j)) = true := by decide
theorem rowFast42_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 42 j)) = true := by decide
theorem rowFast42_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 42 j)) = true := by decide
theorem rowFast42_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 42 j)) = true := by decide
theorem rowFast42_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 42 j)) = true := by decide
theorem rowFast42_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 42 j)) = true := by decide
theorem rowFast42_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 42 j)) = true := by decide
theorem rowFast42_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 42 j)) = true := by decide
theorem rowFast42_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 42 j)) = true := by decide
theorem rowFast42_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 42 j)) = true := by decide
theorem rowFast42_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 42 j)) = true := by decide
theorem rowFast42_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 42 j)) = true := by decide
theorem rowFast42_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 42 j)) = true := by decide
theorem rowFast42_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 42 j)) = true := by decide
theorem rowFast42_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 42 j)) = true := by decide
theorem rowFast42_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 42 j)) = true := by decide
theorem rowFast42 : (List.finRange 90).all (fun j=>decide (resOK 42 j)) = true := by
  have he : List.finRange 90 = rowCols42 := by decide
  rw [he]
  simp only [rowCols42,List.all_append,rowFast42_00,rowFast42_01,rowFast42_02,rowFast42_03,rowFast42_04,rowFast42_05,rowFast42_06,rowFast42_07,rowFast42_08,rowFast42_09,rowFast42_10,rowFast42_11,rowFast42_12,rowFast42_13,rowFast42_14,rowFast42_15,rowFast42_16,rowFast42_17,Bool.and_self]
theorem rowResidual42 : ∀ j : Fin 90,|scale*q 42 j-(∑ b : Fin 90,U 42 b*U j b)-(if (42:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 42 j (of_decide_eq_true (List.all_eq_true.mp rowFast42 j (List.mem_finRange j)))
theorem rowSym42 : ∀ j : Fin 90,q 42 j=q j 42 := by decide
theorem rowDiff42 : ∀ (j : Fin 90) (v : Fin 5),diff (g (42,j)) v=W 42 v-W j v := by decide
theorem rowCoverage42 : ∀ j : Fin 90,(42,j)∈members (g (42,j)) := by decide
#print axioms rowResidual42
#print axioms rowSym42
#print axioms rowDiff42
#print axioms rowCoverage42
end Stencil90
