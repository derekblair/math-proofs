import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols65 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast65_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 65 j)) = true := by decide
theorem rowFast65_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 65 j)) = true := by decide
theorem rowFast65_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 65 j)) = true := by decide
theorem rowFast65_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 65 j)) = true := by decide
theorem rowFast65_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 65 j)) = true := by decide
theorem rowFast65_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 65 j)) = true := by decide
theorem rowFast65_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 65 j)) = true := by decide
theorem rowFast65_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 65 j)) = true := by decide
theorem rowFast65_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 65 j)) = true := by decide
theorem rowFast65_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 65 j)) = true := by decide
theorem rowFast65_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 65 j)) = true := by decide
theorem rowFast65_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 65 j)) = true := by decide
theorem rowFast65_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 65 j)) = true := by decide
theorem rowFast65_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 65 j)) = true := by decide
theorem rowFast65_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 65 j)) = true := by decide
theorem rowFast65_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 65 j)) = true := by decide
theorem rowFast65_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 65 j)) = true := by decide
theorem rowFast65_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 65 j)) = true := by decide
theorem rowFast65 : (List.finRange 90).all (fun j=>decide (resOK 65 j)) = true := by
  have he : List.finRange 90 = rowCols65 := by decide
  rw [he]
  simp only [rowCols65,List.all_append,rowFast65_00,rowFast65_01,rowFast65_02,rowFast65_03,rowFast65_04,rowFast65_05,rowFast65_06,rowFast65_07,rowFast65_08,rowFast65_09,rowFast65_10,rowFast65_11,rowFast65_12,rowFast65_13,rowFast65_14,rowFast65_15,rowFast65_16,rowFast65_17,Bool.and_self]
theorem rowResidual65 : ∀ j : Fin 90,|scale*q 65 j-(∑ b : Fin 90,U 65 b*U j b)-(if (65:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 65 j (of_decide_eq_true (List.all_eq_true.mp rowFast65 j (List.mem_finRange j)))
theorem rowSym65 : ∀ j : Fin 90,q 65 j=q j 65 := by decide
theorem rowDiff65 : ∀ (j : Fin 90) (v : Fin 5),diff (g (65,j)) v=W 65 v-W j v := by decide
theorem rowCoverage65 : ∀ j : Fin 90,(65,j)∈members (g (65,j)) := by decide
#print axioms rowResidual65
#print axioms rowSym65
#print axioms rowDiff65
#print axioms rowCoverage65
end Stencil90
