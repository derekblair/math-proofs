import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols14 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast14_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 14 j)) = true := by decide
theorem rowFast14_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 14 j)) = true := by decide
theorem rowFast14_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 14 j)) = true := by decide
theorem rowFast14_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 14 j)) = true := by decide
theorem rowFast14_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 14 j)) = true := by decide
theorem rowFast14_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 14 j)) = true := by decide
theorem rowFast14_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 14 j)) = true := by decide
theorem rowFast14_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 14 j)) = true := by decide
theorem rowFast14_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 14 j)) = true := by decide
theorem rowFast14_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 14 j)) = true := by decide
theorem rowFast14_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 14 j)) = true := by decide
theorem rowFast14_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 14 j)) = true := by decide
theorem rowFast14_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 14 j)) = true := by decide
theorem rowFast14_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 14 j)) = true := by decide
theorem rowFast14_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 14 j)) = true := by decide
theorem rowFast14_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 14 j)) = true := by decide
theorem rowFast14_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 14 j)) = true := by decide
theorem rowFast14_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 14 j)) = true := by decide
theorem rowFast14 : (List.finRange 90).all (fun j=>decide (resOK 14 j)) = true := by
  have he : List.finRange 90 = rowCols14 := by decide
  rw [he]
  simp only [rowCols14,List.all_append,rowFast14_00,rowFast14_01,rowFast14_02,rowFast14_03,rowFast14_04,rowFast14_05,rowFast14_06,rowFast14_07,rowFast14_08,rowFast14_09,rowFast14_10,rowFast14_11,rowFast14_12,rowFast14_13,rowFast14_14,rowFast14_15,rowFast14_16,rowFast14_17,Bool.and_self]
theorem rowResidual14 : ∀ j : Fin 90,|scale*q 14 j-(∑ b : Fin 90,U 14 b*U j b)-(if (14:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 14 j (of_decide_eq_true (List.all_eq_true.mp rowFast14 j (List.mem_finRange j)))
theorem rowSym14 : ∀ j : Fin 90,q 14 j=q j 14 := by decide
theorem rowDiff14 : ∀ (j : Fin 90) (v : Fin 5),diff (g (14,j)) v=W 14 v-W j v := by decide
theorem rowCoverage14 : ∀ j : Fin 90,(14,j)∈members (g (14,j)) := by decide
#print axioms rowResidual14
#print axioms rowSym14
#print axioms rowDiff14
#print axioms rowCoverage14
end Stencil90
