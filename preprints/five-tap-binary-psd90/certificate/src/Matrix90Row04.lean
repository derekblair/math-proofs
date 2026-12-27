import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols04 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast04_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 4 j)) = true := by decide
theorem rowFast04_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 4 j)) = true := by decide
theorem rowFast04_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 4 j)) = true := by decide
theorem rowFast04_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 4 j)) = true := by decide
theorem rowFast04_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 4 j)) = true := by decide
theorem rowFast04_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 4 j)) = true := by decide
theorem rowFast04_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 4 j)) = true := by decide
theorem rowFast04_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 4 j)) = true := by decide
theorem rowFast04_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 4 j)) = true := by decide
theorem rowFast04_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 4 j)) = true := by decide
theorem rowFast04_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 4 j)) = true := by decide
theorem rowFast04_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 4 j)) = true := by decide
theorem rowFast04_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 4 j)) = true := by decide
theorem rowFast04_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 4 j)) = true := by decide
theorem rowFast04_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 4 j)) = true := by decide
theorem rowFast04_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 4 j)) = true := by decide
theorem rowFast04_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 4 j)) = true := by decide
theorem rowFast04_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 4 j)) = true := by decide
theorem rowFast04 : (List.finRange 90).all (fun j=>decide (resOK 4 j)) = true := by
  have he : List.finRange 90 = rowCols04 := by decide
  rw [he]
  simp only [rowCols04,List.all_append,rowFast04_00,rowFast04_01,rowFast04_02,rowFast04_03,rowFast04_04,rowFast04_05,rowFast04_06,rowFast04_07,rowFast04_08,rowFast04_09,rowFast04_10,rowFast04_11,rowFast04_12,rowFast04_13,rowFast04_14,rowFast04_15,rowFast04_16,rowFast04_17,Bool.and_self]
theorem rowResidual04 : ∀ j : Fin 90,|scale*q 4 j-(∑ b : Fin 90,U 4 b*U j b)-(if (4:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 4 j (of_decide_eq_true (List.all_eq_true.mp rowFast04 j (List.mem_finRange j)))
theorem rowSym04 : ∀ j : Fin 90,q 4 j=q j 4 := by decide
theorem rowDiff04 : ∀ (j : Fin 90) (v : Fin 5),diff (g (4,j)) v=W 4 v-W j v := by decide
theorem rowCoverage04 : ∀ j : Fin 90,(4,j)∈members (g (4,j)) := by decide
#print axioms rowResidual04
#print axioms rowSym04
#print axioms rowDiff04
#print axioms rowCoverage04
end Stencil90
