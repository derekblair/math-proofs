import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols37 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast37_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 37 j)) = true := by decide
theorem rowFast37_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 37 j)) = true := by decide
theorem rowFast37_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 37 j)) = true := by decide
theorem rowFast37_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 37 j)) = true := by decide
theorem rowFast37_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 37 j)) = true := by decide
theorem rowFast37_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 37 j)) = true := by decide
theorem rowFast37_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 37 j)) = true := by decide
theorem rowFast37_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 37 j)) = true := by decide
theorem rowFast37_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 37 j)) = true := by decide
theorem rowFast37_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 37 j)) = true := by decide
theorem rowFast37_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 37 j)) = true := by decide
theorem rowFast37_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 37 j)) = true := by decide
theorem rowFast37_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 37 j)) = true := by decide
theorem rowFast37_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 37 j)) = true := by decide
theorem rowFast37_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 37 j)) = true := by decide
theorem rowFast37_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 37 j)) = true := by decide
theorem rowFast37_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 37 j)) = true := by decide
theorem rowFast37_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 37 j)) = true := by decide
theorem rowFast37 : (List.finRange 90).all (fun j=>decide (resOK 37 j)) = true := by
  have he : List.finRange 90 = rowCols37 := by decide
  rw [he]
  simp only [rowCols37,List.all_append,rowFast37_00,rowFast37_01,rowFast37_02,rowFast37_03,rowFast37_04,rowFast37_05,rowFast37_06,rowFast37_07,rowFast37_08,rowFast37_09,rowFast37_10,rowFast37_11,rowFast37_12,rowFast37_13,rowFast37_14,rowFast37_15,rowFast37_16,rowFast37_17,Bool.and_self]
theorem rowResidual37 : ∀ j : Fin 90,|scale*q 37 j-(∑ b : Fin 90,U 37 b*U j b)-(if (37:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 37 j (of_decide_eq_true (List.all_eq_true.mp rowFast37 j (List.mem_finRange j)))
theorem rowSym37 : ∀ j : Fin 90,q 37 j=q j 37 := by decide
theorem rowDiff37 : ∀ (j : Fin 90) (v : Fin 5),diff (g (37,j)) v=W 37 v-W j v := by decide
theorem rowCoverage37 : ∀ j : Fin 90,(37,j)∈members (g (37,j)) := by decide
#print axioms rowResidual37
#print axioms rowSym37
#print axioms rowDiff37
#print axioms rowCoverage37
end Stencil90
