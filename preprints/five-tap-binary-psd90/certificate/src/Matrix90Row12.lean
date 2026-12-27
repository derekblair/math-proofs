import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols12 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast12_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 12 j)) = true := by decide
theorem rowFast12_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 12 j)) = true := by decide
theorem rowFast12_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 12 j)) = true := by decide
theorem rowFast12_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 12 j)) = true := by decide
theorem rowFast12_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 12 j)) = true := by decide
theorem rowFast12_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 12 j)) = true := by decide
theorem rowFast12_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 12 j)) = true := by decide
theorem rowFast12_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 12 j)) = true := by decide
theorem rowFast12_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 12 j)) = true := by decide
theorem rowFast12_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 12 j)) = true := by decide
theorem rowFast12_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 12 j)) = true := by decide
theorem rowFast12_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 12 j)) = true := by decide
theorem rowFast12_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 12 j)) = true := by decide
theorem rowFast12_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 12 j)) = true := by decide
theorem rowFast12_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 12 j)) = true := by decide
theorem rowFast12_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 12 j)) = true := by decide
theorem rowFast12_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 12 j)) = true := by decide
theorem rowFast12_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 12 j)) = true := by decide
theorem rowFast12 : (List.finRange 90).all (fun j=>decide (resOK 12 j)) = true := by
  have he : List.finRange 90 = rowCols12 := by decide
  rw [he]
  simp only [rowCols12,List.all_append,rowFast12_00,rowFast12_01,rowFast12_02,rowFast12_03,rowFast12_04,rowFast12_05,rowFast12_06,rowFast12_07,rowFast12_08,rowFast12_09,rowFast12_10,rowFast12_11,rowFast12_12,rowFast12_13,rowFast12_14,rowFast12_15,rowFast12_16,rowFast12_17,Bool.and_self]
theorem rowResidual12 : ∀ j : Fin 90,|scale*q 12 j-(∑ b : Fin 90,U 12 b*U j b)-(if (12:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 12 j (of_decide_eq_true (List.all_eq_true.mp rowFast12 j (List.mem_finRange j)))
theorem rowSym12 : ∀ j : Fin 90,q 12 j=q j 12 := by decide
theorem rowDiff12 : ∀ (j : Fin 90) (v : Fin 5),diff (g (12,j)) v=W 12 v-W j v := by decide
theorem rowCoverage12 : ∀ j : Fin 90,(12,j)∈members (g (12,j)) := by decide
#print axioms rowResidual12
#print axioms rowSym12
#print axioms rowDiff12
#print axioms rowCoverage12
end Stencil90
