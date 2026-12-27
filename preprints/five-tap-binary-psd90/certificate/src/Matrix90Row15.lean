import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols15 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast15_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 15 j)) = true := by decide
theorem rowFast15_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 15 j)) = true := by decide
theorem rowFast15_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 15 j)) = true := by decide
theorem rowFast15_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 15 j)) = true := by decide
theorem rowFast15_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 15 j)) = true := by decide
theorem rowFast15_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 15 j)) = true := by decide
theorem rowFast15_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 15 j)) = true := by decide
theorem rowFast15_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 15 j)) = true := by decide
theorem rowFast15_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 15 j)) = true := by decide
theorem rowFast15_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 15 j)) = true := by decide
theorem rowFast15_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 15 j)) = true := by decide
theorem rowFast15_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 15 j)) = true := by decide
theorem rowFast15_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 15 j)) = true := by decide
theorem rowFast15_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 15 j)) = true := by decide
theorem rowFast15_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 15 j)) = true := by decide
theorem rowFast15_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 15 j)) = true := by decide
theorem rowFast15_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 15 j)) = true := by decide
theorem rowFast15_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 15 j)) = true := by decide
theorem rowFast15 : (List.finRange 90).all (fun j=>decide (resOK 15 j)) = true := by
  have he : List.finRange 90 = rowCols15 := by decide
  rw [he]
  simp only [rowCols15,List.all_append,rowFast15_00,rowFast15_01,rowFast15_02,rowFast15_03,rowFast15_04,rowFast15_05,rowFast15_06,rowFast15_07,rowFast15_08,rowFast15_09,rowFast15_10,rowFast15_11,rowFast15_12,rowFast15_13,rowFast15_14,rowFast15_15,rowFast15_16,rowFast15_17,Bool.and_self]
theorem rowResidual15 : ∀ j : Fin 90,|scale*q 15 j-(∑ b : Fin 90,U 15 b*U j b)-(if (15:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 15 j (of_decide_eq_true (List.all_eq_true.mp rowFast15 j (List.mem_finRange j)))
theorem rowSym15 : ∀ j : Fin 90,q 15 j=q j 15 := by decide
theorem rowDiff15 : ∀ (j : Fin 90) (v : Fin 5),diff (g (15,j)) v=W 15 v-W j v := by decide
theorem rowCoverage15 : ∀ j : Fin 90,(15,j)∈members (g (15,j)) := by decide
#print axioms rowResidual15
#print axioms rowSym15
#print axioms rowDiff15
#print axioms rowCoverage15
end Stencil90
