import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols62 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast62_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 62 j)) = true := by decide
theorem rowFast62_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 62 j)) = true := by decide
theorem rowFast62_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 62 j)) = true := by decide
theorem rowFast62_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 62 j)) = true := by decide
theorem rowFast62_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 62 j)) = true := by decide
theorem rowFast62_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 62 j)) = true := by decide
theorem rowFast62_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 62 j)) = true := by decide
theorem rowFast62_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 62 j)) = true := by decide
theorem rowFast62_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 62 j)) = true := by decide
theorem rowFast62_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 62 j)) = true := by decide
theorem rowFast62_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 62 j)) = true := by decide
theorem rowFast62_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 62 j)) = true := by decide
theorem rowFast62_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 62 j)) = true := by decide
theorem rowFast62_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 62 j)) = true := by decide
theorem rowFast62_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 62 j)) = true := by decide
theorem rowFast62_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 62 j)) = true := by decide
theorem rowFast62_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 62 j)) = true := by decide
theorem rowFast62_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 62 j)) = true := by decide
theorem rowFast62 : (List.finRange 90).all (fun j=>decide (resOK 62 j)) = true := by
  have he : List.finRange 90 = rowCols62 := by decide
  rw [he]
  simp only [rowCols62,List.all_append,rowFast62_00,rowFast62_01,rowFast62_02,rowFast62_03,rowFast62_04,rowFast62_05,rowFast62_06,rowFast62_07,rowFast62_08,rowFast62_09,rowFast62_10,rowFast62_11,rowFast62_12,rowFast62_13,rowFast62_14,rowFast62_15,rowFast62_16,rowFast62_17,Bool.and_self]
theorem rowResidual62 : ∀ j : Fin 90,|scale*q 62 j-(∑ b : Fin 90,U 62 b*U j b)-(if (62:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 62 j (of_decide_eq_true (List.all_eq_true.mp rowFast62 j (List.mem_finRange j)))
theorem rowSym62 : ∀ j : Fin 90,q 62 j=q j 62 := by decide
theorem rowDiff62 : ∀ (j : Fin 90) (v : Fin 5),diff (g (62,j)) v=W 62 v-W j v := by decide
theorem rowCoverage62 : ∀ j : Fin 90,(62,j)∈members (g (62,j)) := by decide
#print axioms rowResidual62
#print axioms rowSym62
#print axioms rowDiff62
#print axioms rowCoverage62
end Stencil90
