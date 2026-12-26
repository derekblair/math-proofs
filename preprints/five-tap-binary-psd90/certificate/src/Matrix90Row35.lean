import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols35 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast35_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 35 j)) = true := by decide
theorem rowFast35_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 35 j)) = true := by decide
theorem rowFast35_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 35 j)) = true := by decide
theorem rowFast35_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 35 j)) = true := by decide
theorem rowFast35_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 35 j)) = true := by decide
theorem rowFast35_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 35 j)) = true := by decide
theorem rowFast35_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 35 j)) = true := by decide
theorem rowFast35_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 35 j)) = true := by decide
theorem rowFast35_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 35 j)) = true := by decide
theorem rowFast35_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 35 j)) = true := by decide
theorem rowFast35_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 35 j)) = true := by decide
theorem rowFast35_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 35 j)) = true := by decide
theorem rowFast35_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 35 j)) = true := by decide
theorem rowFast35_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 35 j)) = true := by decide
theorem rowFast35_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 35 j)) = true := by decide
theorem rowFast35_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 35 j)) = true := by decide
theorem rowFast35_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 35 j)) = true := by decide
theorem rowFast35_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 35 j)) = true := by decide
theorem rowFast35 : (List.finRange 90).all (fun j=>decide (resOK 35 j)) = true := by
  have he : List.finRange 90 = rowCols35 := by decide
  rw [he]
  simp only [rowCols35,List.all_append,rowFast35_00,rowFast35_01,rowFast35_02,rowFast35_03,rowFast35_04,rowFast35_05,rowFast35_06,rowFast35_07,rowFast35_08,rowFast35_09,rowFast35_10,rowFast35_11,rowFast35_12,rowFast35_13,rowFast35_14,rowFast35_15,rowFast35_16,rowFast35_17,Bool.and_self]
theorem rowResidual35 : ∀ j : Fin 90,|scale*q 35 j-(∑ b : Fin 90,U 35 b*U j b)-(if (35:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 35 j (of_decide_eq_true (List.all_eq_true.mp rowFast35 j (List.mem_finRange j)))
theorem rowSym35 : ∀ j : Fin 90,q 35 j=q j 35 := by decide
theorem rowDiff35 : ∀ (j : Fin 90) (v : Fin 5),diff (g (35,j)) v=W 35 v-W j v := by decide
theorem rowCoverage35 : ∀ j : Fin 90,(35,j)∈members (g (35,j)) := by decide
#print axioms rowResidual35
#print axioms rowSym35
#print axioms rowDiff35
#print axioms rowCoverage35
end Stencil90
