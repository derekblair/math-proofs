import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols74 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast74_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 74 j)) = true := by decide
theorem rowFast74_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 74 j)) = true := by decide
theorem rowFast74_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 74 j)) = true := by decide
theorem rowFast74_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 74 j)) = true := by decide
theorem rowFast74_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 74 j)) = true := by decide
theorem rowFast74_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 74 j)) = true := by decide
theorem rowFast74_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 74 j)) = true := by decide
theorem rowFast74_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 74 j)) = true := by decide
theorem rowFast74_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 74 j)) = true := by decide
theorem rowFast74_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 74 j)) = true := by decide
theorem rowFast74_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 74 j)) = true := by decide
theorem rowFast74_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 74 j)) = true := by decide
theorem rowFast74_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 74 j)) = true := by decide
theorem rowFast74_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 74 j)) = true := by decide
theorem rowFast74_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 74 j)) = true := by decide
theorem rowFast74_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 74 j)) = true := by decide
theorem rowFast74_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 74 j)) = true := by decide
theorem rowFast74_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 74 j)) = true := by decide
theorem rowFast74 : (List.finRange 90).all (fun j=>decide (resOK 74 j)) = true := by
  have he : List.finRange 90 = rowCols74 := by decide
  rw [he]
  simp only [rowCols74,List.all_append,rowFast74_00,rowFast74_01,rowFast74_02,rowFast74_03,rowFast74_04,rowFast74_05,rowFast74_06,rowFast74_07,rowFast74_08,rowFast74_09,rowFast74_10,rowFast74_11,rowFast74_12,rowFast74_13,rowFast74_14,rowFast74_15,rowFast74_16,rowFast74_17,Bool.and_self]
theorem rowResidual74 : ∀ j : Fin 90,|scale*q 74 j-(∑ b : Fin 90,U 74 b*U j b)-(if (74:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 74 j (of_decide_eq_true (List.all_eq_true.mp rowFast74 j (List.mem_finRange j)))
theorem rowSym74 : ∀ j : Fin 90,q 74 j=q j 74 := by decide
theorem rowDiff74 : ∀ (j : Fin 90) (v : Fin 5),diff (g (74,j)) v=W 74 v-W j v := by decide
theorem rowCoverage74 : ∀ j : Fin 90,(74,j)∈members (g (74,j)) := by decide
#print axioms rowResidual74
#print axioms rowSym74
#print axioms rowDiff74
#print axioms rowCoverage74
end Stencil90
