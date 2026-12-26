import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols09 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast09_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 9 j)) = true := by decide
theorem rowFast09_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 9 j)) = true := by decide
theorem rowFast09_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 9 j)) = true := by decide
theorem rowFast09_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 9 j)) = true := by decide
theorem rowFast09_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 9 j)) = true := by decide
theorem rowFast09_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 9 j)) = true := by decide
theorem rowFast09_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 9 j)) = true := by decide
theorem rowFast09_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 9 j)) = true := by decide
theorem rowFast09_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 9 j)) = true := by decide
theorem rowFast09_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 9 j)) = true := by decide
theorem rowFast09_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 9 j)) = true := by decide
theorem rowFast09_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 9 j)) = true := by decide
theorem rowFast09_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 9 j)) = true := by decide
theorem rowFast09_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 9 j)) = true := by decide
theorem rowFast09_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 9 j)) = true := by decide
theorem rowFast09_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 9 j)) = true := by decide
theorem rowFast09_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 9 j)) = true := by decide
theorem rowFast09_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 9 j)) = true := by decide
theorem rowFast09 : (List.finRange 90).all (fun j=>decide (resOK 9 j)) = true := by
  have he : List.finRange 90 = rowCols09 := by decide
  rw [he]
  simp only [rowCols09,List.all_append,rowFast09_00,rowFast09_01,rowFast09_02,rowFast09_03,rowFast09_04,rowFast09_05,rowFast09_06,rowFast09_07,rowFast09_08,rowFast09_09,rowFast09_10,rowFast09_11,rowFast09_12,rowFast09_13,rowFast09_14,rowFast09_15,rowFast09_16,rowFast09_17,Bool.and_self]
theorem rowResidual09 : ∀ j : Fin 90,|scale*q 9 j-(∑ b : Fin 90,U 9 b*U j b)-(if (9:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 9 j (of_decide_eq_true (List.all_eq_true.mp rowFast09 j (List.mem_finRange j)))
theorem rowSym09 : ∀ j : Fin 90,q 9 j=q j 9 := by decide
theorem rowDiff09 : ∀ (j : Fin 90) (v : Fin 5),diff (g (9,j)) v=W 9 v-W j v := by decide
theorem rowCoverage09 : ∀ j : Fin 90,(9,j)∈members (g (9,j)) := by decide
#print axioms rowResidual09
#print axioms rowSym09
#print axioms rowDiff09
#print axioms rowCoverage09
end Stencil90
