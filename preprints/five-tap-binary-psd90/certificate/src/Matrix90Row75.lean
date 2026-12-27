import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols75 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast75_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 75 j)) = true := by decide
theorem rowFast75_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 75 j)) = true := by decide
theorem rowFast75_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 75 j)) = true := by decide
theorem rowFast75_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 75 j)) = true := by decide
theorem rowFast75_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 75 j)) = true := by decide
theorem rowFast75_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 75 j)) = true := by decide
theorem rowFast75_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 75 j)) = true := by decide
theorem rowFast75_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 75 j)) = true := by decide
theorem rowFast75_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 75 j)) = true := by decide
theorem rowFast75_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 75 j)) = true := by decide
theorem rowFast75_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 75 j)) = true := by decide
theorem rowFast75_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 75 j)) = true := by decide
theorem rowFast75_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 75 j)) = true := by decide
theorem rowFast75_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 75 j)) = true := by decide
theorem rowFast75_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 75 j)) = true := by decide
theorem rowFast75_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 75 j)) = true := by decide
theorem rowFast75_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 75 j)) = true := by decide
theorem rowFast75_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 75 j)) = true := by decide
theorem rowFast75 : (List.finRange 90).all (fun j=>decide (resOK 75 j)) = true := by
  have he : List.finRange 90 = rowCols75 := by decide
  rw [he]
  simp only [rowCols75,List.all_append,rowFast75_00,rowFast75_01,rowFast75_02,rowFast75_03,rowFast75_04,rowFast75_05,rowFast75_06,rowFast75_07,rowFast75_08,rowFast75_09,rowFast75_10,rowFast75_11,rowFast75_12,rowFast75_13,rowFast75_14,rowFast75_15,rowFast75_16,rowFast75_17,Bool.and_self]
theorem rowResidual75 : ∀ j : Fin 90,|scale*q 75 j-(∑ b : Fin 90,U 75 b*U j b)-(if (75:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 75 j (of_decide_eq_true (List.all_eq_true.mp rowFast75 j (List.mem_finRange j)))
theorem rowSym75 : ∀ j : Fin 90,q 75 j=q j 75 := by decide
theorem rowDiff75 : ∀ (j : Fin 90) (v : Fin 5),diff (g (75,j)) v=W 75 v-W j v := by decide
theorem rowCoverage75 : ∀ j : Fin 90,(75,j)∈members (g (75,j)) := by decide
#print axioms rowResidual75
#print axioms rowSym75
#print axioms rowDiff75
#print axioms rowCoverage75
end Stencil90
