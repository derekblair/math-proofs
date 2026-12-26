import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols26 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast26_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 26 j)) = true := by decide
theorem rowFast26_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 26 j)) = true := by decide
theorem rowFast26_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 26 j)) = true := by decide
theorem rowFast26_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 26 j)) = true := by decide
theorem rowFast26_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 26 j)) = true := by decide
theorem rowFast26_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 26 j)) = true := by decide
theorem rowFast26_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 26 j)) = true := by decide
theorem rowFast26_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 26 j)) = true := by decide
theorem rowFast26_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 26 j)) = true := by decide
theorem rowFast26_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 26 j)) = true := by decide
theorem rowFast26_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 26 j)) = true := by decide
theorem rowFast26_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 26 j)) = true := by decide
theorem rowFast26_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 26 j)) = true := by decide
theorem rowFast26_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 26 j)) = true := by decide
theorem rowFast26_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 26 j)) = true := by decide
theorem rowFast26_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 26 j)) = true := by decide
theorem rowFast26_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 26 j)) = true := by decide
theorem rowFast26_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 26 j)) = true := by decide
theorem rowFast26 : (List.finRange 90).all (fun j=>decide (resOK 26 j)) = true := by
  have he : List.finRange 90 = rowCols26 := by decide
  rw [he]
  simp only [rowCols26,List.all_append,rowFast26_00,rowFast26_01,rowFast26_02,rowFast26_03,rowFast26_04,rowFast26_05,rowFast26_06,rowFast26_07,rowFast26_08,rowFast26_09,rowFast26_10,rowFast26_11,rowFast26_12,rowFast26_13,rowFast26_14,rowFast26_15,rowFast26_16,rowFast26_17,Bool.and_self]
theorem rowResidual26 : ∀ j : Fin 90,|scale*q 26 j-(∑ b : Fin 90,U 26 b*U j b)-(if (26:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 26 j (of_decide_eq_true (List.all_eq_true.mp rowFast26 j (List.mem_finRange j)))
theorem rowSym26 : ∀ j : Fin 90,q 26 j=q j 26 := by decide
theorem rowDiff26 : ∀ (j : Fin 90) (v : Fin 5),diff (g (26,j)) v=W 26 v-W j v := by decide
theorem rowCoverage26 : ∀ j : Fin 90,(26,j)∈members (g (26,j)) := by decide
#print axioms rowResidual26
#print axioms rowSym26
#print axioms rowDiff26
#print axioms rowCoverage26
end Stencil90
