import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols61 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast61_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 61 j)) = true := by decide
theorem rowFast61_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 61 j)) = true := by decide
theorem rowFast61_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 61 j)) = true := by decide
theorem rowFast61_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 61 j)) = true := by decide
theorem rowFast61_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 61 j)) = true := by decide
theorem rowFast61_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 61 j)) = true := by decide
theorem rowFast61_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 61 j)) = true := by decide
theorem rowFast61_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 61 j)) = true := by decide
theorem rowFast61_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 61 j)) = true := by decide
theorem rowFast61_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 61 j)) = true := by decide
theorem rowFast61_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 61 j)) = true := by decide
theorem rowFast61_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 61 j)) = true := by decide
theorem rowFast61_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 61 j)) = true := by decide
theorem rowFast61_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 61 j)) = true := by decide
theorem rowFast61_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 61 j)) = true := by decide
theorem rowFast61_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 61 j)) = true := by decide
theorem rowFast61_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 61 j)) = true := by decide
theorem rowFast61_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 61 j)) = true := by decide
theorem rowFast61 : (List.finRange 90).all (fun j=>decide (resOK 61 j)) = true := by
  have he : List.finRange 90 = rowCols61 := by decide
  rw [he]
  simp only [rowCols61,List.all_append,rowFast61_00,rowFast61_01,rowFast61_02,rowFast61_03,rowFast61_04,rowFast61_05,rowFast61_06,rowFast61_07,rowFast61_08,rowFast61_09,rowFast61_10,rowFast61_11,rowFast61_12,rowFast61_13,rowFast61_14,rowFast61_15,rowFast61_16,rowFast61_17,Bool.and_self]
theorem rowResidual61 : ∀ j : Fin 90,|scale*q 61 j-(∑ b : Fin 90,U 61 b*U j b)-(if (61:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 61 j (of_decide_eq_true (List.all_eq_true.mp rowFast61 j (List.mem_finRange j)))
theorem rowSym61 : ∀ j : Fin 90,q 61 j=q j 61 := by decide
theorem rowDiff61 : ∀ (j : Fin 90) (v : Fin 5),diff (g (61,j)) v=W 61 v-W j v := by decide
theorem rowCoverage61 : ∀ j : Fin 90,(61,j)∈members (g (61,j)) := by decide
#print axioms rowResidual61
#print axioms rowSym61
#print axioms rowDiff61
#print axioms rowCoverage61
end Stencil90
