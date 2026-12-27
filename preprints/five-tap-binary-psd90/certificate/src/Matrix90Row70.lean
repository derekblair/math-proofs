import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols70 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast70_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 70 j)) = true := by decide
theorem rowFast70_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 70 j)) = true := by decide
theorem rowFast70_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 70 j)) = true := by decide
theorem rowFast70_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 70 j)) = true := by decide
theorem rowFast70_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 70 j)) = true := by decide
theorem rowFast70_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 70 j)) = true := by decide
theorem rowFast70_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 70 j)) = true := by decide
theorem rowFast70_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 70 j)) = true := by decide
theorem rowFast70_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 70 j)) = true := by decide
theorem rowFast70_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 70 j)) = true := by decide
theorem rowFast70_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 70 j)) = true := by decide
theorem rowFast70_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 70 j)) = true := by decide
theorem rowFast70_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 70 j)) = true := by decide
theorem rowFast70_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 70 j)) = true := by decide
theorem rowFast70_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 70 j)) = true := by decide
theorem rowFast70_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 70 j)) = true := by decide
theorem rowFast70_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 70 j)) = true := by decide
theorem rowFast70_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 70 j)) = true := by decide
theorem rowFast70 : (List.finRange 90).all (fun j=>decide (resOK 70 j)) = true := by
  have he : List.finRange 90 = rowCols70 := by decide
  rw [he]
  simp only [rowCols70,List.all_append,rowFast70_00,rowFast70_01,rowFast70_02,rowFast70_03,rowFast70_04,rowFast70_05,rowFast70_06,rowFast70_07,rowFast70_08,rowFast70_09,rowFast70_10,rowFast70_11,rowFast70_12,rowFast70_13,rowFast70_14,rowFast70_15,rowFast70_16,rowFast70_17,Bool.and_self]
theorem rowResidual70 : ∀ j : Fin 90,|scale*q 70 j-(∑ b : Fin 90,U 70 b*U j b)-(if (70:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 70 j (of_decide_eq_true (List.all_eq_true.mp rowFast70 j (List.mem_finRange j)))
theorem rowSym70 : ∀ j : Fin 90,q 70 j=q j 70 := by decide
theorem rowDiff70 : ∀ (j : Fin 90) (v : Fin 5),diff (g (70,j)) v=W 70 v-W j v := by decide
theorem rowCoverage70 : ∀ j : Fin 90,(70,j)∈members (g (70,j)) := by decide
#print axioms rowResidual70
#print axioms rowSym70
#print axioms rowDiff70
#print axioms rowCoverage70
end Stencil90
