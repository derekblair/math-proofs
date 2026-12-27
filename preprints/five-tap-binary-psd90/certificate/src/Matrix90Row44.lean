import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols44 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast44_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 44 j)) = true := by decide
theorem rowFast44_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 44 j)) = true := by decide
theorem rowFast44_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 44 j)) = true := by decide
theorem rowFast44_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 44 j)) = true := by decide
theorem rowFast44_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 44 j)) = true := by decide
theorem rowFast44_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 44 j)) = true := by decide
theorem rowFast44_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 44 j)) = true := by decide
theorem rowFast44_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 44 j)) = true := by decide
theorem rowFast44_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 44 j)) = true := by decide
theorem rowFast44_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 44 j)) = true := by decide
theorem rowFast44_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 44 j)) = true := by decide
theorem rowFast44_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 44 j)) = true := by decide
theorem rowFast44_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 44 j)) = true := by decide
theorem rowFast44_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 44 j)) = true := by decide
theorem rowFast44_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 44 j)) = true := by decide
theorem rowFast44_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 44 j)) = true := by decide
theorem rowFast44_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 44 j)) = true := by decide
theorem rowFast44_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 44 j)) = true := by decide
theorem rowFast44 : (List.finRange 90).all (fun j=>decide (resOK 44 j)) = true := by
  have he : List.finRange 90 = rowCols44 := by decide
  rw [he]
  simp only [rowCols44,List.all_append,rowFast44_00,rowFast44_01,rowFast44_02,rowFast44_03,rowFast44_04,rowFast44_05,rowFast44_06,rowFast44_07,rowFast44_08,rowFast44_09,rowFast44_10,rowFast44_11,rowFast44_12,rowFast44_13,rowFast44_14,rowFast44_15,rowFast44_16,rowFast44_17,Bool.and_self]
theorem rowResidual44 : ∀ j : Fin 90,|scale*q 44 j-(∑ b : Fin 90,U 44 b*U j b)-(if (44:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 44 j (of_decide_eq_true (List.all_eq_true.mp rowFast44 j (List.mem_finRange j)))
theorem rowSym44 : ∀ j : Fin 90,q 44 j=q j 44 := by decide
theorem rowDiff44 : ∀ (j : Fin 90) (v : Fin 5),diff (g (44,j)) v=W 44 v-W j v := by decide
theorem rowCoverage44 : ∀ j : Fin 90,(44,j)∈members (g (44,j)) := by decide
#print axioms rowResidual44
#print axioms rowSym44
#print axioms rowDiff44
#print axioms rowCoverage44
end Stencil90
