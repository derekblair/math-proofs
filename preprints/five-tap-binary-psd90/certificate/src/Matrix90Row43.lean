import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols43 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast43_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 43 j)) = true := by decide
theorem rowFast43_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 43 j)) = true := by decide
theorem rowFast43_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 43 j)) = true := by decide
theorem rowFast43_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 43 j)) = true := by decide
theorem rowFast43_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 43 j)) = true := by decide
theorem rowFast43_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 43 j)) = true := by decide
theorem rowFast43_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 43 j)) = true := by decide
theorem rowFast43_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 43 j)) = true := by decide
theorem rowFast43_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 43 j)) = true := by decide
theorem rowFast43_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 43 j)) = true := by decide
theorem rowFast43_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 43 j)) = true := by decide
theorem rowFast43_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 43 j)) = true := by decide
theorem rowFast43_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 43 j)) = true := by decide
theorem rowFast43_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 43 j)) = true := by decide
theorem rowFast43_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 43 j)) = true := by decide
theorem rowFast43_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 43 j)) = true := by decide
theorem rowFast43_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 43 j)) = true := by decide
theorem rowFast43_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 43 j)) = true := by decide
theorem rowFast43 : (List.finRange 90).all (fun j=>decide (resOK 43 j)) = true := by
  have he : List.finRange 90 = rowCols43 := by decide
  rw [he]
  simp only [rowCols43,List.all_append,rowFast43_00,rowFast43_01,rowFast43_02,rowFast43_03,rowFast43_04,rowFast43_05,rowFast43_06,rowFast43_07,rowFast43_08,rowFast43_09,rowFast43_10,rowFast43_11,rowFast43_12,rowFast43_13,rowFast43_14,rowFast43_15,rowFast43_16,rowFast43_17,Bool.and_self]
theorem rowResidual43 : ∀ j : Fin 90,|scale*q 43 j-(∑ b : Fin 90,U 43 b*U j b)-(if (43:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 43 j (of_decide_eq_true (List.all_eq_true.mp rowFast43 j (List.mem_finRange j)))
theorem rowSym43 : ∀ j : Fin 90,q 43 j=q j 43 := by decide
theorem rowDiff43 : ∀ (j : Fin 90) (v : Fin 5),diff (g (43,j)) v=W 43 v-W j v := by decide
theorem rowCoverage43 : ∀ j : Fin 90,(43,j)∈members (g (43,j)) := by decide
#print axioms rowResidual43
#print axioms rowSym43
#print axioms rowDiff43
#print axioms rowCoverage43
end Stencil90
