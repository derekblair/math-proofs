import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols17 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast17_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 17 j)) = true := by decide
theorem rowFast17_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 17 j)) = true := by decide
theorem rowFast17_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 17 j)) = true := by decide
theorem rowFast17_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 17 j)) = true := by decide
theorem rowFast17_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 17 j)) = true := by decide
theorem rowFast17_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 17 j)) = true := by decide
theorem rowFast17_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 17 j)) = true := by decide
theorem rowFast17_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 17 j)) = true := by decide
theorem rowFast17_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 17 j)) = true := by decide
theorem rowFast17_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 17 j)) = true := by decide
theorem rowFast17_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 17 j)) = true := by decide
theorem rowFast17_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 17 j)) = true := by decide
theorem rowFast17_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 17 j)) = true := by decide
theorem rowFast17_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 17 j)) = true := by decide
theorem rowFast17_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 17 j)) = true := by decide
theorem rowFast17_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 17 j)) = true := by decide
theorem rowFast17_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 17 j)) = true := by decide
theorem rowFast17_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 17 j)) = true := by decide
theorem rowFast17 : (List.finRange 90).all (fun j=>decide (resOK 17 j)) = true := by
  have he : List.finRange 90 = rowCols17 := by decide
  rw [he]
  simp only [rowCols17,List.all_append,rowFast17_00,rowFast17_01,rowFast17_02,rowFast17_03,rowFast17_04,rowFast17_05,rowFast17_06,rowFast17_07,rowFast17_08,rowFast17_09,rowFast17_10,rowFast17_11,rowFast17_12,rowFast17_13,rowFast17_14,rowFast17_15,rowFast17_16,rowFast17_17,Bool.and_self]
theorem rowResidual17 : ∀ j : Fin 90,|scale*q 17 j-(∑ b : Fin 90,U 17 b*U j b)-(if (17:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 17 j (of_decide_eq_true (List.all_eq_true.mp rowFast17 j (List.mem_finRange j)))
theorem rowSym17 : ∀ j : Fin 90,q 17 j=q j 17 := by decide
theorem rowDiff17 : ∀ (j : Fin 90) (v : Fin 5),diff (g (17,j)) v=W 17 v-W j v := by decide
theorem rowCoverage17 : ∀ j : Fin 90,(17,j)∈members (g (17,j)) := by decide
#print axioms rowResidual17
#print axioms rowSym17
#print axioms rowDiff17
#print axioms rowCoverage17
end Stencil90
