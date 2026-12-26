import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols41 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast41_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 41 j)) = true := by decide
theorem rowFast41_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 41 j)) = true := by decide
theorem rowFast41_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 41 j)) = true := by decide
theorem rowFast41_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 41 j)) = true := by decide
theorem rowFast41_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 41 j)) = true := by decide
theorem rowFast41_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 41 j)) = true := by decide
theorem rowFast41_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 41 j)) = true := by decide
theorem rowFast41_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 41 j)) = true := by decide
theorem rowFast41_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 41 j)) = true := by decide
theorem rowFast41_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 41 j)) = true := by decide
theorem rowFast41_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 41 j)) = true := by decide
theorem rowFast41_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 41 j)) = true := by decide
theorem rowFast41_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 41 j)) = true := by decide
theorem rowFast41_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 41 j)) = true := by decide
theorem rowFast41_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 41 j)) = true := by decide
theorem rowFast41_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 41 j)) = true := by decide
theorem rowFast41_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 41 j)) = true := by decide
theorem rowFast41_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 41 j)) = true := by decide
theorem rowFast41 : (List.finRange 90).all (fun j=>decide (resOK 41 j)) = true := by
  have he : List.finRange 90 = rowCols41 := by decide
  rw [he]
  simp only [rowCols41,List.all_append,rowFast41_00,rowFast41_01,rowFast41_02,rowFast41_03,rowFast41_04,rowFast41_05,rowFast41_06,rowFast41_07,rowFast41_08,rowFast41_09,rowFast41_10,rowFast41_11,rowFast41_12,rowFast41_13,rowFast41_14,rowFast41_15,rowFast41_16,rowFast41_17,Bool.and_self]
theorem rowResidual41 : ∀ j : Fin 90,|scale*q 41 j-(∑ b : Fin 90,U 41 b*U j b)-(if (41:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 41 j (of_decide_eq_true (List.all_eq_true.mp rowFast41 j (List.mem_finRange j)))
theorem rowSym41 : ∀ j : Fin 90,q 41 j=q j 41 := by decide
theorem rowDiff41 : ∀ (j : Fin 90) (v : Fin 5),diff (g (41,j)) v=W 41 v-W j v := by decide
theorem rowCoverage41 : ∀ j : Fin 90,(41,j)∈members (g (41,j)) := by decide
#print axioms rowResidual41
#print axioms rowSym41
#print axioms rowDiff41
#print axioms rowCoverage41
end Stencil90
