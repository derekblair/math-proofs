import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols29 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast29_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 29 j)) = true := by decide
theorem rowFast29_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 29 j)) = true := by decide
theorem rowFast29_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 29 j)) = true := by decide
theorem rowFast29_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 29 j)) = true := by decide
theorem rowFast29_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 29 j)) = true := by decide
theorem rowFast29_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 29 j)) = true := by decide
theorem rowFast29_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 29 j)) = true := by decide
theorem rowFast29_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 29 j)) = true := by decide
theorem rowFast29_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 29 j)) = true := by decide
theorem rowFast29_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 29 j)) = true := by decide
theorem rowFast29_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 29 j)) = true := by decide
theorem rowFast29_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 29 j)) = true := by decide
theorem rowFast29_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 29 j)) = true := by decide
theorem rowFast29_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 29 j)) = true := by decide
theorem rowFast29_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 29 j)) = true := by decide
theorem rowFast29_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 29 j)) = true := by decide
theorem rowFast29_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 29 j)) = true := by decide
theorem rowFast29_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 29 j)) = true := by decide
theorem rowFast29 : (List.finRange 90).all (fun j=>decide (resOK 29 j)) = true := by
  have he : List.finRange 90 = rowCols29 := by decide
  rw [he]
  simp only [rowCols29,List.all_append,rowFast29_00,rowFast29_01,rowFast29_02,rowFast29_03,rowFast29_04,rowFast29_05,rowFast29_06,rowFast29_07,rowFast29_08,rowFast29_09,rowFast29_10,rowFast29_11,rowFast29_12,rowFast29_13,rowFast29_14,rowFast29_15,rowFast29_16,rowFast29_17,Bool.and_self]
theorem rowResidual29 : ∀ j : Fin 90,|scale*q 29 j-(∑ b : Fin 90,U 29 b*U j b)-(if (29:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 29 j (of_decide_eq_true (List.all_eq_true.mp rowFast29 j (List.mem_finRange j)))
theorem rowSym29 : ∀ j : Fin 90,q 29 j=q j 29 := by decide
theorem rowDiff29 : ∀ (j : Fin 90) (v : Fin 5),diff (g (29,j)) v=W 29 v-W j v := by decide
theorem rowCoverage29 : ∀ j : Fin 90,(29,j)∈members (g (29,j)) := by decide
#print axioms rowResidual29
#print axioms rowSym29
#print axioms rowDiff29
#print axioms rowCoverage29
end Stencil90
