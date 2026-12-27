import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols68 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast68_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 68 j)) = true := by decide
theorem rowFast68_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 68 j)) = true := by decide
theorem rowFast68_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 68 j)) = true := by decide
theorem rowFast68_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 68 j)) = true := by decide
theorem rowFast68_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 68 j)) = true := by decide
theorem rowFast68_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 68 j)) = true := by decide
theorem rowFast68_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 68 j)) = true := by decide
theorem rowFast68_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 68 j)) = true := by decide
theorem rowFast68_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 68 j)) = true := by decide
theorem rowFast68_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 68 j)) = true := by decide
theorem rowFast68_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 68 j)) = true := by decide
theorem rowFast68_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 68 j)) = true := by decide
theorem rowFast68_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 68 j)) = true := by decide
theorem rowFast68_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 68 j)) = true := by decide
theorem rowFast68_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 68 j)) = true := by decide
theorem rowFast68_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 68 j)) = true := by decide
theorem rowFast68_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 68 j)) = true := by decide
theorem rowFast68_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 68 j)) = true := by decide
theorem rowFast68 : (List.finRange 90).all (fun j=>decide (resOK 68 j)) = true := by
  have he : List.finRange 90 = rowCols68 := by decide
  rw [he]
  simp only [rowCols68,List.all_append,rowFast68_00,rowFast68_01,rowFast68_02,rowFast68_03,rowFast68_04,rowFast68_05,rowFast68_06,rowFast68_07,rowFast68_08,rowFast68_09,rowFast68_10,rowFast68_11,rowFast68_12,rowFast68_13,rowFast68_14,rowFast68_15,rowFast68_16,rowFast68_17,Bool.and_self]
theorem rowResidual68 : ∀ j : Fin 90,|scale*q 68 j-(∑ b : Fin 90,U 68 b*U j b)-(if (68:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 68 j (of_decide_eq_true (List.all_eq_true.mp rowFast68 j (List.mem_finRange j)))
theorem rowSym68 : ∀ j : Fin 90,q 68 j=q j 68 := by decide
theorem rowDiff68 : ∀ (j : Fin 90) (v : Fin 5),diff (g (68,j)) v=W 68 v-W j v := by decide
theorem rowCoverage68 : ∀ j : Fin 90,(68,j)∈members (g (68,j)) := by decide
#print axioms rowResidual68
#print axioms rowSym68
#print axioms rowDiff68
#print axioms rowCoverage68
end Stencil90
