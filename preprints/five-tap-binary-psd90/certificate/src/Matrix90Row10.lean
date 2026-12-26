import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols10 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast10_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 10 j)) = true := by decide
theorem rowFast10_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 10 j)) = true := by decide
theorem rowFast10_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 10 j)) = true := by decide
theorem rowFast10_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 10 j)) = true := by decide
theorem rowFast10_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 10 j)) = true := by decide
theorem rowFast10_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 10 j)) = true := by decide
theorem rowFast10_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 10 j)) = true := by decide
theorem rowFast10_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 10 j)) = true := by decide
theorem rowFast10_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 10 j)) = true := by decide
theorem rowFast10_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 10 j)) = true := by decide
theorem rowFast10_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 10 j)) = true := by decide
theorem rowFast10_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 10 j)) = true := by decide
theorem rowFast10_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 10 j)) = true := by decide
theorem rowFast10_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 10 j)) = true := by decide
theorem rowFast10_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 10 j)) = true := by decide
theorem rowFast10_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 10 j)) = true := by decide
theorem rowFast10_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 10 j)) = true := by decide
theorem rowFast10_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 10 j)) = true := by decide
theorem rowFast10 : (List.finRange 90).all (fun j=>decide (resOK 10 j)) = true := by
  have he : List.finRange 90 = rowCols10 := by decide
  rw [he]
  simp only [rowCols10,List.all_append,rowFast10_00,rowFast10_01,rowFast10_02,rowFast10_03,rowFast10_04,rowFast10_05,rowFast10_06,rowFast10_07,rowFast10_08,rowFast10_09,rowFast10_10,rowFast10_11,rowFast10_12,rowFast10_13,rowFast10_14,rowFast10_15,rowFast10_16,rowFast10_17,Bool.and_self]
theorem rowResidual10 : ∀ j : Fin 90,|scale*q 10 j-(∑ b : Fin 90,U 10 b*U j b)-(if (10:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 10 j (of_decide_eq_true (List.all_eq_true.mp rowFast10 j (List.mem_finRange j)))
theorem rowSym10 : ∀ j : Fin 90,q 10 j=q j 10 := by decide
theorem rowDiff10 : ∀ (j : Fin 90) (v : Fin 5),diff (g (10,j)) v=W 10 v-W j v := by decide
theorem rowCoverage10 : ∀ j : Fin 90,(10,j)∈members (g (10,j)) := by decide
#print axioms rowResidual10
#print axioms rowSym10
#print axioms rowDiff10
#print axioms rowCoverage10
end Stencil90
