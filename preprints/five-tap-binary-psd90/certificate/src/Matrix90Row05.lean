import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols05 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast05_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 5 j)) = true := by decide
theorem rowFast05_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 5 j)) = true := by decide
theorem rowFast05_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 5 j)) = true := by decide
theorem rowFast05_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 5 j)) = true := by decide
theorem rowFast05_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 5 j)) = true := by decide
theorem rowFast05_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 5 j)) = true := by decide
theorem rowFast05_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 5 j)) = true := by decide
theorem rowFast05_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 5 j)) = true := by decide
theorem rowFast05_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 5 j)) = true := by decide
theorem rowFast05_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 5 j)) = true := by decide
theorem rowFast05_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 5 j)) = true := by decide
theorem rowFast05_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 5 j)) = true := by decide
theorem rowFast05_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 5 j)) = true := by decide
theorem rowFast05_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 5 j)) = true := by decide
theorem rowFast05_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 5 j)) = true := by decide
theorem rowFast05_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 5 j)) = true := by decide
theorem rowFast05_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 5 j)) = true := by decide
theorem rowFast05_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 5 j)) = true := by decide
theorem rowFast05 : (List.finRange 90).all (fun j=>decide (resOK 5 j)) = true := by
  have he : List.finRange 90 = rowCols05 := by decide
  rw [he]
  simp only [rowCols05,List.all_append,rowFast05_00,rowFast05_01,rowFast05_02,rowFast05_03,rowFast05_04,rowFast05_05,rowFast05_06,rowFast05_07,rowFast05_08,rowFast05_09,rowFast05_10,rowFast05_11,rowFast05_12,rowFast05_13,rowFast05_14,rowFast05_15,rowFast05_16,rowFast05_17,Bool.and_self]
theorem rowResidual05 : ∀ j : Fin 90,|scale*q 5 j-(∑ b : Fin 90,U 5 b*U j b)-(if (5:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 5 j (of_decide_eq_true (List.all_eq_true.mp rowFast05 j (List.mem_finRange j)))
theorem rowSym05 : ∀ j : Fin 90,q 5 j=q j 5 := by decide
theorem rowDiff05 : ∀ (j : Fin 90) (v : Fin 5),diff (g (5,j)) v=W 5 v-W j v := by decide
theorem rowCoverage05 : ∀ j : Fin 90,(5,j)∈members (g (5,j)) := by decide
#print axioms rowResidual05
#print axioms rowSym05
#print axioms rowDiff05
#print axioms rowCoverage05
end Stencil90
