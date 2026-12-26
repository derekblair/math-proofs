import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols50 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast50_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 50 j)) = true := by decide
theorem rowFast50_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 50 j)) = true := by decide
theorem rowFast50_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 50 j)) = true := by decide
theorem rowFast50_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 50 j)) = true := by decide
theorem rowFast50_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 50 j)) = true := by decide
theorem rowFast50_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 50 j)) = true := by decide
theorem rowFast50_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 50 j)) = true := by decide
theorem rowFast50_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 50 j)) = true := by decide
theorem rowFast50_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 50 j)) = true := by decide
theorem rowFast50_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 50 j)) = true := by decide
theorem rowFast50_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 50 j)) = true := by decide
theorem rowFast50_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 50 j)) = true := by decide
theorem rowFast50_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 50 j)) = true := by decide
theorem rowFast50_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 50 j)) = true := by decide
theorem rowFast50_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 50 j)) = true := by decide
theorem rowFast50_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 50 j)) = true := by decide
theorem rowFast50_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 50 j)) = true := by decide
theorem rowFast50_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 50 j)) = true := by decide
theorem rowFast50 : (List.finRange 90).all (fun j=>decide (resOK 50 j)) = true := by
  have he : List.finRange 90 = rowCols50 := by decide
  rw [he]
  simp only [rowCols50,List.all_append,rowFast50_00,rowFast50_01,rowFast50_02,rowFast50_03,rowFast50_04,rowFast50_05,rowFast50_06,rowFast50_07,rowFast50_08,rowFast50_09,rowFast50_10,rowFast50_11,rowFast50_12,rowFast50_13,rowFast50_14,rowFast50_15,rowFast50_16,rowFast50_17,Bool.and_self]
theorem rowResidual50 : ∀ j : Fin 90,|scale*q 50 j-(∑ b : Fin 90,U 50 b*U j b)-(if (50:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 50 j (of_decide_eq_true (List.all_eq_true.mp rowFast50 j (List.mem_finRange j)))
theorem rowSym50 : ∀ j : Fin 90,q 50 j=q j 50 := by decide
theorem rowDiff50 : ∀ (j : Fin 90) (v : Fin 5),diff (g (50,j)) v=W 50 v-W j v := by decide
theorem rowCoverage50 : ∀ j : Fin 90,(50,j)∈members (g (50,j)) := by decide
#print axioms rowResidual50
#print axioms rowSym50
#print axioms rowDiff50
#print axioms rowCoverage50
end Stencil90
