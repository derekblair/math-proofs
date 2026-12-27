import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols38 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast38_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 38 j)) = true := by decide
theorem rowFast38_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 38 j)) = true := by decide
theorem rowFast38_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 38 j)) = true := by decide
theorem rowFast38_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 38 j)) = true := by decide
theorem rowFast38_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 38 j)) = true := by decide
theorem rowFast38_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 38 j)) = true := by decide
theorem rowFast38_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 38 j)) = true := by decide
theorem rowFast38_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 38 j)) = true := by decide
theorem rowFast38_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 38 j)) = true := by decide
theorem rowFast38_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 38 j)) = true := by decide
theorem rowFast38_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 38 j)) = true := by decide
theorem rowFast38_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 38 j)) = true := by decide
theorem rowFast38_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 38 j)) = true := by decide
theorem rowFast38_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 38 j)) = true := by decide
theorem rowFast38_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 38 j)) = true := by decide
theorem rowFast38_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 38 j)) = true := by decide
theorem rowFast38_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 38 j)) = true := by decide
theorem rowFast38_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 38 j)) = true := by decide
theorem rowFast38 : (List.finRange 90).all (fun j=>decide (resOK 38 j)) = true := by
  have he : List.finRange 90 = rowCols38 := by decide
  rw [he]
  simp only [rowCols38,List.all_append,rowFast38_00,rowFast38_01,rowFast38_02,rowFast38_03,rowFast38_04,rowFast38_05,rowFast38_06,rowFast38_07,rowFast38_08,rowFast38_09,rowFast38_10,rowFast38_11,rowFast38_12,rowFast38_13,rowFast38_14,rowFast38_15,rowFast38_16,rowFast38_17,Bool.and_self]
theorem rowResidual38 : ∀ j : Fin 90,|scale*q 38 j-(∑ b : Fin 90,U 38 b*U j b)-(if (38:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 38 j (of_decide_eq_true (List.all_eq_true.mp rowFast38 j (List.mem_finRange j)))
theorem rowSym38 : ∀ j : Fin 90,q 38 j=q j 38 := by decide
theorem rowDiff38 : ∀ (j : Fin 90) (v : Fin 5),diff (g (38,j)) v=W 38 v-W j v := by decide
theorem rowCoverage38 : ∀ j : Fin 90,(38,j)∈members (g (38,j)) := by decide
#print axioms rowResidual38
#print axioms rowSym38
#print axioms rowDiff38
#print axioms rowCoverage38
end Stencil90
