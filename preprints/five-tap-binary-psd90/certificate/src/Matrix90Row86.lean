import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols86 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast86_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 86 j)) = true := by decide
theorem rowFast86_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 86 j)) = true := by decide
theorem rowFast86_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 86 j)) = true := by decide
theorem rowFast86_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 86 j)) = true := by decide
theorem rowFast86_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 86 j)) = true := by decide
theorem rowFast86_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 86 j)) = true := by decide
theorem rowFast86_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 86 j)) = true := by decide
theorem rowFast86_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 86 j)) = true := by decide
theorem rowFast86_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 86 j)) = true := by decide
theorem rowFast86_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 86 j)) = true := by decide
theorem rowFast86_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 86 j)) = true := by decide
theorem rowFast86_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 86 j)) = true := by decide
theorem rowFast86_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 86 j)) = true := by decide
theorem rowFast86_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 86 j)) = true := by decide
theorem rowFast86_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 86 j)) = true := by decide
theorem rowFast86_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 86 j)) = true := by decide
theorem rowFast86_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 86 j)) = true := by decide
theorem rowFast86_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 86 j)) = true := by decide
theorem rowFast86 : (List.finRange 90).all (fun j=>decide (resOK 86 j)) = true := by
  have he : List.finRange 90 = rowCols86 := by decide
  rw [he]
  simp only [rowCols86,List.all_append,rowFast86_00,rowFast86_01,rowFast86_02,rowFast86_03,rowFast86_04,rowFast86_05,rowFast86_06,rowFast86_07,rowFast86_08,rowFast86_09,rowFast86_10,rowFast86_11,rowFast86_12,rowFast86_13,rowFast86_14,rowFast86_15,rowFast86_16,rowFast86_17,Bool.and_self]
theorem rowResidual86 : ∀ j : Fin 90,|scale*q 86 j-(∑ b : Fin 90,U 86 b*U j b)-(if (86:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 86 j (of_decide_eq_true (List.all_eq_true.mp rowFast86 j (List.mem_finRange j)))
theorem rowSym86 : ∀ j : Fin 90,q 86 j=q j 86 := by decide
theorem rowDiff86 : ∀ (j : Fin 90) (v : Fin 5),diff (g (86,j)) v=W 86 v-W j v := by decide
theorem rowCoverage86 : ∀ j : Fin 90,(86,j)∈members (g (86,j)) := by decide
#print axioms rowResidual86
#print axioms rowSym86
#print axioms rowDiff86
#print axioms rowCoverage86
end Stencil90
