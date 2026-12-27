import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols71 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast71_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 71 j)) = true := by decide
theorem rowFast71_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 71 j)) = true := by decide
theorem rowFast71_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 71 j)) = true := by decide
theorem rowFast71_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 71 j)) = true := by decide
theorem rowFast71_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 71 j)) = true := by decide
theorem rowFast71_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 71 j)) = true := by decide
theorem rowFast71_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 71 j)) = true := by decide
theorem rowFast71_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 71 j)) = true := by decide
theorem rowFast71_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 71 j)) = true := by decide
theorem rowFast71_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 71 j)) = true := by decide
theorem rowFast71_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 71 j)) = true := by decide
theorem rowFast71_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 71 j)) = true := by decide
theorem rowFast71_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 71 j)) = true := by decide
theorem rowFast71_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 71 j)) = true := by decide
theorem rowFast71_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 71 j)) = true := by decide
theorem rowFast71_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 71 j)) = true := by decide
theorem rowFast71_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 71 j)) = true := by decide
theorem rowFast71_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 71 j)) = true := by decide
theorem rowFast71 : (List.finRange 90).all (fun j=>decide (resOK 71 j)) = true := by
  have he : List.finRange 90 = rowCols71 := by decide
  rw [he]
  simp only [rowCols71,List.all_append,rowFast71_00,rowFast71_01,rowFast71_02,rowFast71_03,rowFast71_04,rowFast71_05,rowFast71_06,rowFast71_07,rowFast71_08,rowFast71_09,rowFast71_10,rowFast71_11,rowFast71_12,rowFast71_13,rowFast71_14,rowFast71_15,rowFast71_16,rowFast71_17,Bool.and_self]
theorem rowResidual71 : ∀ j : Fin 90,|scale*q 71 j-(∑ b : Fin 90,U 71 b*U j b)-(if (71:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 71 j (of_decide_eq_true (List.all_eq_true.mp rowFast71 j (List.mem_finRange j)))
theorem rowSym71 : ∀ j : Fin 90,q 71 j=q j 71 := by decide
theorem rowDiff71 : ∀ (j : Fin 90) (v : Fin 5),diff (g (71,j)) v=W 71 v-W j v := by decide
theorem rowCoverage71 : ∀ j : Fin 90,(71,j)∈members (g (71,j)) := by decide
#print axioms rowResidual71
#print axioms rowSym71
#print axioms rowDiff71
#print axioms rowCoverage71
end Stencil90
