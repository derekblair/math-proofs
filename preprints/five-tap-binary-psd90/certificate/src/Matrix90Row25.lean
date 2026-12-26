import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols25 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast25_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 25 j)) = true := by decide
theorem rowFast25_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 25 j)) = true := by decide
theorem rowFast25_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 25 j)) = true := by decide
theorem rowFast25_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 25 j)) = true := by decide
theorem rowFast25_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 25 j)) = true := by decide
theorem rowFast25_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 25 j)) = true := by decide
theorem rowFast25_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 25 j)) = true := by decide
theorem rowFast25_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 25 j)) = true := by decide
theorem rowFast25_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 25 j)) = true := by decide
theorem rowFast25_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 25 j)) = true := by decide
theorem rowFast25_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 25 j)) = true := by decide
theorem rowFast25_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 25 j)) = true := by decide
theorem rowFast25_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 25 j)) = true := by decide
theorem rowFast25_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 25 j)) = true := by decide
theorem rowFast25_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 25 j)) = true := by decide
theorem rowFast25_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 25 j)) = true := by decide
theorem rowFast25_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 25 j)) = true := by decide
theorem rowFast25_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 25 j)) = true := by decide
theorem rowFast25 : (List.finRange 90).all (fun j=>decide (resOK 25 j)) = true := by
  have he : List.finRange 90 = rowCols25 := by decide
  rw [he]
  simp only [rowCols25,List.all_append,rowFast25_00,rowFast25_01,rowFast25_02,rowFast25_03,rowFast25_04,rowFast25_05,rowFast25_06,rowFast25_07,rowFast25_08,rowFast25_09,rowFast25_10,rowFast25_11,rowFast25_12,rowFast25_13,rowFast25_14,rowFast25_15,rowFast25_16,rowFast25_17,Bool.and_self]
theorem rowResidual25 : ∀ j : Fin 90,|scale*q 25 j-(∑ b : Fin 90,U 25 b*U j b)-(if (25:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 25 j (of_decide_eq_true (List.all_eq_true.mp rowFast25 j (List.mem_finRange j)))
theorem rowSym25 : ∀ j : Fin 90,q 25 j=q j 25 := by decide
theorem rowDiff25 : ∀ (j : Fin 90) (v : Fin 5),diff (g (25,j)) v=W 25 v-W j v := by decide
theorem rowCoverage25 : ∀ j : Fin 90,(25,j)∈members (g (25,j)) := by decide
#print axioms rowResidual25
#print axioms rowSym25
#print axioms rowDiff25
#print axioms rowCoverage25
end Stencil90
