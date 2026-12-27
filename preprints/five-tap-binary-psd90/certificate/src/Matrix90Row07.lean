import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols07 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast07_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 7 j)) = true := by decide
theorem rowFast07_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 7 j)) = true := by decide
theorem rowFast07_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 7 j)) = true := by decide
theorem rowFast07_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 7 j)) = true := by decide
theorem rowFast07_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 7 j)) = true := by decide
theorem rowFast07_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 7 j)) = true := by decide
theorem rowFast07_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 7 j)) = true := by decide
theorem rowFast07_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 7 j)) = true := by decide
theorem rowFast07_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 7 j)) = true := by decide
theorem rowFast07_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 7 j)) = true := by decide
theorem rowFast07_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 7 j)) = true := by decide
theorem rowFast07_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 7 j)) = true := by decide
theorem rowFast07_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 7 j)) = true := by decide
theorem rowFast07_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 7 j)) = true := by decide
theorem rowFast07_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 7 j)) = true := by decide
theorem rowFast07_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 7 j)) = true := by decide
theorem rowFast07_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 7 j)) = true := by decide
theorem rowFast07_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 7 j)) = true := by decide
theorem rowFast07 : (List.finRange 90).all (fun j=>decide (resOK 7 j)) = true := by
  have he : List.finRange 90 = rowCols07 := by decide
  rw [he]
  simp only [rowCols07,List.all_append,rowFast07_00,rowFast07_01,rowFast07_02,rowFast07_03,rowFast07_04,rowFast07_05,rowFast07_06,rowFast07_07,rowFast07_08,rowFast07_09,rowFast07_10,rowFast07_11,rowFast07_12,rowFast07_13,rowFast07_14,rowFast07_15,rowFast07_16,rowFast07_17,Bool.and_self]
theorem rowResidual07 : ∀ j : Fin 90,|scale*q 7 j-(∑ b : Fin 90,U 7 b*U j b)-(if (7:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 7 j (of_decide_eq_true (List.all_eq_true.mp rowFast07 j (List.mem_finRange j)))
theorem rowSym07 : ∀ j : Fin 90,q 7 j=q j 7 := by decide
theorem rowDiff07 : ∀ (j : Fin 90) (v : Fin 5),diff (g (7,j)) v=W 7 v-W j v := by decide
theorem rowCoverage07 : ∀ j : Fin 90,(7,j)∈members (g (7,j)) := by decide
#print axioms rowResidual07
#print axioms rowSym07
#print axioms rowDiff07
#print axioms rowCoverage07
end Stencil90
