import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols06 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast06_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 6 j)) = true := by decide
theorem rowFast06_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 6 j)) = true := by decide
theorem rowFast06_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 6 j)) = true := by decide
theorem rowFast06_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 6 j)) = true := by decide
theorem rowFast06_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 6 j)) = true := by decide
theorem rowFast06_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 6 j)) = true := by decide
theorem rowFast06_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 6 j)) = true := by decide
theorem rowFast06_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 6 j)) = true := by decide
theorem rowFast06_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 6 j)) = true := by decide
theorem rowFast06_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 6 j)) = true := by decide
theorem rowFast06_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 6 j)) = true := by decide
theorem rowFast06_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 6 j)) = true := by decide
theorem rowFast06_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 6 j)) = true := by decide
theorem rowFast06_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 6 j)) = true := by decide
theorem rowFast06_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 6 j)) = true := by decide
theorem rowFast06_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 6 j)) = true := by decide
theorem rowFast06_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 6 j)) = true := by decide
theorem rowFast06_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 6 j)) = true := by decide
theorem rowFast06 : (List.finRange 90).all (fun j=>decide (resOK 6 j)) = true := by
  have he : List.finRange 90 = rowCols06 := by decide
  rw [he]
  simp only [rowCols06,List.all_append,rowFast06_00,rowFast06_01,rowFast06_02,rowFast06_03,rowFast06_04,rowFast06_05,rowFast06_06,rowFast06_07,rowFast06_08,rowFast06_09,rowFast06_10,rowFast06_11,rowFast06_12,rowFast06_13,rowFast06_14,rowFast06_15,rowFast06_16,rowFast06_17,Bool.and_self]
theorem rowResidual06 : ∀ j : Fin 90,|scale*q 6 j-(∑ b : Fin 90,U 6 b*U j b)-(if (6:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 6 j (of_decide_eq_true (List.all_eq_true.mp rowFast06 j (List.mem_finRange j)))
theorem rowSym06 : ∀ j : Fin 90,q 6 j=q j 6 := by decide
theorem rowDiff06 : ∀ (j : Fin 90) (v : Fin 5),diff (g (6,j)) v=W 6 v-W j v := by decide
theorem rowCoverage06 : ∀ j : Fin 90,(6,j)∈members (g (6,j)) := by decide
#print axioms rowResidual06
#print axioms rowSym06
#print axioms rowDiff06
#print axioms rowCoverage06
end Stencil90
