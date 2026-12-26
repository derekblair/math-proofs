import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols82 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast82_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 82 j)) = true := by decide
theorem rowFast82_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 82 j)) = true := by decide
theorem rowFast82_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 82 j)) = true := by decide
theorem rowFast82_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 82 j)) = true := by decide
theorem rowFast82_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 82 j)) = true := by decide
theorem rowFast82_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 82 j)) = true := by decide
theorem rowFast82_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 82 j)) = true := by decide
theorem rowFast82_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 82 j)) = true := by decide
theorem rowFast82_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 82 j)) = true := by decide
theorem rowFast82_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 82 j)) = true := by decide
theorem rowFast82_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 82 j)) = true := by decide
theorem rowFast82_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 82 j)) = true := by decide
theorem rowFast82_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 82 j)) = true := by decide
theorem rowFast82_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 82 j)) = true := by decide
theorem rowFast82_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 82 j)) = true := by decide
theorem rowFast82_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 82 j)) = true := by decide
theorem rowFast82_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 82 j)) = true := by decide
theorem rowFast82_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 82 j)) = true := by decide
theorem rowFast82 : (List.finRange 90).all (fun j=>decide (resOK 82 j)) = true := by
  have he : List.finRange 90 = rowCols82 := by decide
  rw [he]
  simp only [rowCols82,List.all_append,rowFast82_00,rowFast82_01,rowFast82_02,rowFast82_03,rowFast82_04,rowFast82_05,rowFast82_06,rowFast82_07,rowFast82_08,rowFast82_09,rowFast82_10,rowFast82_11,rowFast82_12,rowFast82_13,rowFast82_14,rowFast82_15,rowFast82_16,rowFast82_17,Bool.and_self]
theorem rowResidual82 : ∀ j : Fin 90,|scale*q 82 j-(∑ b : Fin 90,U 82 b*U j b)-(if (82:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 82 j (of_decide_eq_true (List.all_eq_true.mp rowFast82 j (List.mem_finRange j)))
theorem rowSym82 : ∀ j : Fin 90,q 82 j=q j 82 := by decide
theorem rowDiff82 : ∀ (j : Fin 90) (v : Fin 5),diff (g (82,j)) v=W 82 v-W j v := by decide
theorem rowCoverage82 : ∀ j : Fin 90,(82,j)∈members (g (82,j)) := by decide
#print axioms rowResidual82
#print axioms rowSym82
#print axioms rowDiff82
#print axioms rowCoverage82
end Stencil90
