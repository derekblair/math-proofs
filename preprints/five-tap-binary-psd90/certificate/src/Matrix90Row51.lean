import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols51 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast51_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 51 j)) = true := by decide
theorem rowFast51_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 51 j)) = true := by decide
theorem rowFast51_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 51 j)) = true := by decide
theorem rowFast51_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 51 j)) = true := by decide
theorem rowFast51_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 51 j)) = true := by decide
theorem rowFast51_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 51 j)) = true := by decide
theorem rowFast51_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 51 j)) = true := by decide
theorem rowFast51_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 51 j)) = true := by decide
theorem rowFast51_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 51 j)) = true := by decide
theorem rowFast51_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 51 j)) = true := by decide
theorem rowFast51_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 51 j)) = true := by decide
theorem rowFast51_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 51 j)) = true := by decide
theorem rowFast51_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 51 j)) = true := by decide
theorem rowFast51_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 51 j)) = true := by decide
theorem rowFast51_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 51 j)) = true := by decide
theorem rowFast51_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 51 j)) = true := by decide
theorem rowFast51_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 51 j)) = true := by decide
theorem rowFast51_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 51 j)) = true := by decide
theorem rowFast51 : (List.finRange 90).all (fun j=>decide (resOK 51 j)) = true := by
  have he : List.finRange 90 = rowCols51 := by decide
  rw [he]
  simp only [rowCols51,List.all_append,rowFast51_00,rowFast51_01,rowFast51_02,rowFast51_03,rowFast51_04,rowFast51_05,rowFast51_06,rowFast51_07,rowFast51_08,rowFast51_09,rowFast51_10,rowFast51_11,rowFast51_12,rowFast51_13,rowFast51_14,rowFast51_15,rowFast51_16,rowFast51_17,Bool.and_self]
theorem rowResidual51 : ∀ j : Fin 90,|scale*q 51 j-(∑ b : Fin 90,U 51 b*U j b)-(if (51:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 51 j (of_decide_eq_true (List.all_eq_true.mp rowFast51 j (List.mem_finRange j)))
theorem rowSym51 : ∀ j : Fin 90,q 51 j=q j 51 := by decide
theorem rowDiff51 : ∀ (j : Fin 90) (v : Fin 5),diff (g (51,j)) v=W 51 v-W j v := by decide
theorem rowCoverage51 : ∀ j : Fin 90,(51,j)∈members (g (51,j)) := by decide
#print axioms rowResidual51
#print axioms rowSym51
#print axioms rowDiff51
#print axioms rowCoverage51
end Stencil90
