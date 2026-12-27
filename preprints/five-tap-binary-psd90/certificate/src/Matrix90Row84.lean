import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols84 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast84_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 84 j)) = true := by decide
theorem rowFast84_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 84 j)) = true := by decide
theorem rowFast84_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 84 j)) = true := by decide
theorem rowFast84_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 84 j)) = true := by decide
theorem rowFast84_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 84 j)) = true := by decide
theorem rowFast84_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 84 j)) = true := by decide
theorem rowFast84_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 84 j)) = true := by decide
theorem rowFast84_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 84 j)) = true := by decide
theorem rowFast84_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 84 j)) = true := by decide
theorem rowFast84_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 84 j)) = true := by decide
theorem rowFast84_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 84 j)) = true := by decide
theorem rowFast84_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 84 j)) = true := by decide
theorem rowFast84_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 84 j)) = true := by decide
theorem rowFast84_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 84 j)) = true := by decide
theorem rowFast84_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 84 j)) = true := by decide
theorem rowFast84_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 84 j)) = true := by decide
theorem rowFast84_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 84 j)) = true := by decide
theorem rowFast84_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 84 j)) = true := by decide
theorem rowFast84 : (List.finRange 90).all (fun j=>decide (resOK 84 j)) = true := by
  have he : List.finRange 90 = rowCols84 := by decide
  rw [he]
  simp only [rowCols84,List.all_append,rowFast84_00,rowFast84_01,rowFast84_02,rowFast84_03,rowFast84_04,rowFast84_05,rowFast84_06,rowFast84_07,rowFast84_08,rowFast84_09,rowFast84_10,rowFast84_11,rowFast84_12,rowFast84_13,rowFast84_14,rowFast84_15,rowFast84_16,rowFast84_17,Bool.and_self]
theorem rowResidual84 : ∀ j : Fin 90,|scale*q 84 j-(∑ b : Fin 90,U 84 b*U j b)-(if (84:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 84 j (of_decide_eq_true (List.all_eq_true.mp rowFast84 j (List.mem_finRange j)))
theorem rowSym84 : ∀ j : Fin 90,q 84 j=q j 84 := by decide
theorem rowDiff84 : ∀ (j : Fin 90) (v : Fin 5),diff (g (84,j)) v=W 84 v-W j v := by decide
theorem rowCoverage84 : ∀ j : Fin 90,(84,j)∈members (g (84,j)) := by decide
#print axioms rowResidual84
#print axioms rowSym84
#print axioms rowDiff84
#print axioms rowCoverage84
end Stencil90
