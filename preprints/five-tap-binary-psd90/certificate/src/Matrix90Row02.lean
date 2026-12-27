import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols02 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast02_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 2 j)) = true := by decide
theorem rowFast02_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 2 j)) = true := by decide
theorem rowFast02_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 2 j)) = true := by decide
theorem rowFast02_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 2 j)) = true := by decide
theorem rowFast02_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 2 j)) = true := by decide
theorem rowFast02_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 2 j)) = true := by decide
theorem rowFast02_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 2 j)) = true := by decide
theorem rowFast02_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 2 j)) = true := by decide
theorem rowFast02_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 2 j)) = true := by decide
theorem rowFast02_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 2 j)) = true := by decide
theorem rowFast02_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 2 j)) = true := by decide
theorem rowFast02_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 2 j)) = true := by decide
theorem rowFast02_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 2 j)) = true := by decide
theorem rowFast02_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 2 j)) = true := by decide
theorem rowFast02_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 2 j)) = true := by decide
theorem rowFast02_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 2 j)) = true := by decide
theorem rowFast02_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 2 j)) = true := by decide
theorem rowFast02_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 2 j)) = true := by decide
theorem rowFast02 : (List.finRange 90).all (fun j=>decide (resOK 2 j)) = true := by
  have he : List.finRange 90 = rowCols02 := by decide
  rw [he]
  simp only [rowCols02,List.all_append,rowFast02_00,rowFast02_01,rowFast02_02,rowFast02_03,rowFast02_04,rowFast02_05,rowFast02_06,rowFast02_07,rowFast02_08,rowFast02_09,rowFast02_10,rowFast02_11,rowFast02_12,rowFast02_13,rowFast02_14,rowFast02_15,rowFast02_16,rowFast02_17,Bool.and_self]
theorem rowResidual02 : ∀ j : Fin 90,|scale*q 2 j-(∑ b : Fin 90,U 2 b*U j b)-(if (2:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 2 j (of_decide_eq_true (List.all_eq_true.mp rowFast02 j (List.mem_finRange j)))
theorem rowSym02 : ∀ j : Fin 90,q 2 j=q j 2 := by decide
theorem rowDiff02 : ∀ (j : Fin 90) (v : Fin 5),diff (g (2,j)) v=W 2 v-W j v := by decide
theorem rowCoverage02 : ∀ j : Fin 90,(2,j)∈members (g (2,j)) := by decide
#print axioms rowResidual02
#print axioms rowSym02
#print axioms rowDiff02
#print axioms rowCoverage02
end Stencil90
