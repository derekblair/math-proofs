import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols27 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast27_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 27 j)) = true := by decide
theorem rowFast27_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 27 j)) = true := by decide
theorem rowFast27_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 27 j)) = true := by decide
theorem rowFast27_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 27 j)) = true := by decide
theorem rowFast27_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 27 j)) = true := by decide
theorem rowFast27_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 27 j)) = true := by decide
theorem rowFast27_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 27 j)) = true := by decide
theorem rowFast27_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 27 j)) = true := by decide
theorem rowFast27_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 27 j)) = true := by decide
theorem rowFast27_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 27 j)) = true := by decide
theorem rowFast27_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 27 j)) = true := by decide
theorem rowFast27_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 27 j)) = true := by decide
theorem rowFast27_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 27 j)) = true := by decide
theorem rowFast27_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 27 j)) = true := by decide
theorem rowFast27_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 27 j)) = true := by decide
theorem rowFast27_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 27 j)) = true := by decide
theorem rowFast27_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 27 j)) = true := by decide
theorem rowFast27_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 27 j)) = true := by decide
theorem rowFast27 : (List.finRange 90).all (fun j=>decide (resOK 27 j)) = true := by
  have he : List.finRange 90 = rowCols27 := by decide
  rw [he]
  simp only [rowCols27,List.all_append,rowFast27_00,rowFast27_01,rowFast27_02,rowFast27_03,rowFast27_04,rowFast27_05,rowFast27_06,rowFast27_07,rowFast27_08,rowFast27_09,rowFast27_10,rowFast27_11,rowFast27_12,rowFast27_13,rowFast27_14,rowFast27_15,rowFast27_16,rowFast27_17,Bool.and_self]
theorem rowResidual27 : ∀ j : Fin 90,|scale*q 27 j-(∑ b : Fin 90,U 27 b*U j b)-(if (27:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 27 j (of_decide_eq_true (List.all_eq_true.mp rowFast27 j (List.mem_finRange j)))
theorem rowSym27 : ∀ j : Fin 90,q 27 j=q j 27 := by decide
theorem rowDiff27 : ∀ (j : Fin 90) (v : Fin 5),diff (g (27,j)) v=W 27 v-W j v := by decide
theorem rowCoverage27 : ∀ j : Fin 90,(27,j)∈members (g (27,j)) := by decide
#print axioms rowResidual27
#print axioms rowSym27
#print axioms rowDiff27
#print axioms rowCoverage27
end Stencil90
