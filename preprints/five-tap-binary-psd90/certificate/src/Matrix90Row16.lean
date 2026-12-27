import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols16 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast16_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 16 j)) = true := by decide
theorem rowFast16_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 16 j)) = true := by decide
theorem rowFast16_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 16 j)) = true := by decide
theorem rowFast16_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 16 j)) = true := by decide
theorem rowFast16_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 16 j)) = true := by decide
theorem rowFast16_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 16 j)) = true := by decide
theorem rowFast16_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 16 j)) = true := by decide
theorem rowFast16_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 16 j)) = true := by decide
theorem rowFast16_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 16 j)) = true := by decide
theorem rowFast16_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 16 j)) = true := by decide
theorem rowFast16_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 16 j)) = true := by decide
theorem rowFast16_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 16 j)) = true := by decide
theorem rowFast16_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 16 j)) = true := by decide
theorem rowFast16_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 16 j)) = true := by decide
theorem rowFast16_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 16 j)) = true := by decide
theorem rowFast16_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 16 j)) = true := by decide
theorem rowFast16_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 16 j)) = true := by decide
theorem rowFast16_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 16 j)) = true := by decide
theorem rowFast16 : (List.finRange 90).all (fun j=>decide (resOK 16 j)) = true := by
  have he : List.finRange 90 = rowCols16 := by decide
  rw [he]
  simp only [rowCols16,List.all_append,rowFast16_00,rowFast16_01,rowFast16_02,rowFast16_03,rowFast16_04,rowFast16_05,rowFast16_06,rowFast16_07,rowFast16_08,rowFast16_09,rowFast16_10,rowFast16_11,rowFast16_12,rowFast16_13,rowFast16_14,rowFast16_15,rowFast16_16,rowFast16_17,Bool.and_self]
theorem rowResidual16 : ∀ j : Fin 90,|scale*q 16 j-(∑ b : Fin 90,U 16 b*U j b)-(if (16:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 16 j (of_decide_eq_true (List.all_eq_true.mp rowFast16 j (List.mem_finRange j)))
theorem rowSym16 : ∀ j : Fin 90,q 16 j=q j 16 := by decide
theorem rowDiff16 : ∀ (j : Fin 90) (v : Fin 5),diff (g (16,j)) v=W 16 v-W j v := by decide
theorem rowCoverage16 : ∀ j : Fin 90,(16,j)∈members (g (16,j)) := by decide
#print axioms rowResidual16
#print axioms rowSym16
#print axioms rowDiff16
#print axioms rowCoverage16
end Stencil90
