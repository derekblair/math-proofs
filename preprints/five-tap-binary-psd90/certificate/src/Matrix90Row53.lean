import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols53 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast53_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 53 j)) = true := by decide
theorem rowFast53_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 53 j)) = true := by decide
theorem rowFast53_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 53 j)) = true := by decide
theorem rowFast53_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 53 j)) = true := by decide
theorem rowFast53_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 53 j)) = true := by decide
theorem rowFast53_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 53 j)) = true := by decide
theorem rowFast53_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 53 j)) = true := by decide
theorem rowFast53_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 53 j)) = true := by decide
theorem rowFast53_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 53 j)) = true := by decide
theorem rowFast53_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 53 j)) = true := by decide
theorem rowFast53_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 53 j)) = true := by decide
theorem rowFast53_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 53 j)) = true := by decide
theorem rowFast53_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 53 j)) = true := by decide
theorem rowFast53_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 53 j)) = true := by decide
theorem rowFast53_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 53 j)) = true := by decide
theorem rowFast53_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 53 j)) = true := by decide
theorem rowFast53_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 53 j)) = true := by decide
theorem rowFast53_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 53 j)) = true := by decide
theorem rowFast53 : (List.finRange 90).all (fun j=>decide (resOK 53 j)) = true := by
  have he : List.finRange 90 = rowCols53 := by decide
  rw [he]
  simp only [rowCols53,List.all_append,rowFast53_00,rowFast53_01,rowFast53_02,rowFast53_03,rowFast53_04,rowFast53_05,rowFast53_06,rowFast53_07,rowFast53_08,rowFast53_09,rowFast53_10,rowFast53_11,rowFast53_12,rowFast53_13,rowFast53_14,rowFast53_15,rowFast53_16,rowFast53_17,Bool.and_self]
theorem rowResidual53 : ∀ j : Fin 90,|scale*q 53 j-(∑ b : Fin 90,U 53 b*U j b)-(if (53:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 53 j (of_decide_eq_true (List.all_eq_true.mp rowFast53 j (List.mem_finRange j)))
theorem rowSym53 : ∀ j : Fin 90,q 53 j=q j 53 := by decide
theorem rowDiff53 : ∀ (j : Fin 90) (v : Fin 5),diff (g (53,j)) v=W 53 v-W j v := by decide
theorem rowCoverage53 : ∀ j : Fin 90,(53,j)∈members (g (53,j)) := by decide
#print axioms rowResidual53
#print axioms rowSym53
#print axioms rowDiff53
#print axioms rowCoverage53
end Stencil90
