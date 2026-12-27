import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols88 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast88_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 88 j)) = true := by decide
theorem rowFast88_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 88 j)) = true := by decide
theorem rowFast88_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 88 j)) = true := by decide
theorem rowFast88_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 88 j)) = true := by decide
theorem rowFast88_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 88 j)) = true := by decide
theorem rowFast88_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 88 j)) = true := by decide
theorem rowFast88_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 88 j)) = true := by decide
theorem rowFast88_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 88 j)) = true := by decide
theorem rowFast88_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 88 j)) = true := by decide
theorem rowFast88_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 88 j)) = true := by decide
theorem rowFast88_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 88 j)) = true := by decide
theorem rowFast88_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 88 j)) = true := by decide
theorem rowFast88_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 88 j)) = true := by decide
theorem rowFast88_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 88 j)) = true := by decide
theorem rowFast88_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 88 j)) = true := by decide
theorem rowFast88_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 88 j)) = true := by decide
theorem rowFast88_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 88 j)) = true := by decide
theorem rowFast88_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 88 j)) = true := by decide
theorem rowFast88 : (List.finRange 90).all (fun j=>decide (resOK 88 j)) = true := by
  have he : List.finRange 90 = rowCols88 := by decide
  rw [he]
  simp only [rowCols88,List.all_append,rowFast88_00,rowFast88_01,rowFast88_02,rowFast88_03,rowFast88_04,rowFast88_05,rowFast88_06,rowFast88_07,rowFast88_08,rowFast88_09,rowFast88_10,rowFast88_11,rowFast88_12,rowFast88_13,rowFast88_14,rowFast88_15,rowFast88_16,rowFast88_17,Bool.and_self]
theorem rowResidual88 : ∀ j : Fin 90,|scale*q 88 j-(∑ b : Fin 90,U 88 b*U j b)-(if (88:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 88 j (of_decide_eq_true (List.all_eq_true.mp rowFast88 j (List.mem_finRange j)))
theorem rowSym88 : ∀ j : Fin 90,q 88 j=q j 88 := by decide
theorem rowDiff88 : ∀ (j : Fin 90) (v : Fin 5),diff (g (88,j)) v=W 88 v-W j v := by decide
theorem rowCoverage88 : ∀ j : Fin 90,(88,j)∈members (g (88,j)) := by decide
#print axioms rowResidual88
#print axioms rowSym88
#print axioms rowDiff88
#print axioms rowCoverage88
end Stencil90
