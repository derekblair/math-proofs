import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols24 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast24_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 24 j)) = true := by decide
theorem rowFast24_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 24 j)) = true := by decide
theorem rowFast24_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 24 j)) = true := by decide
theorem rowFast24_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 24 j)) = true := by decide
theorem rowFast24_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 24 j)) = true := by decide
theorem rowFast24_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 24 j)) = true := by decide
theorem rowFast24_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 24 j)) = true := by decide
theorem rowFast24_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 24 j)) = true := by decide
theorem rowFast24_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 24 j)) = true := by decide
theorem rowFast24_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 24 j)) = true := by decide
theorem rowFast24_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 24 j)) = true := by decide
theorem rowFast24_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 24 j)) = true := by decide
theorem rowFast24_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 24 j)) = true := by decide
theorem rowFast24_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 24 j)) = true := by decide
theorem rowFast24_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 24 j)) = true := by decide
theorem rowFast24_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 24 j)) = true := by decide
theorem rowFast24_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 24 j)) = true := by decide
theorem rowFast24_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 24 j)) = true := by decide
theorem rowFast24 : (List.finRange 90).all (fun j=>decide (resOK 24 j)) = true := by
  have he : List.finRange 90 = rowCols24 := by decide
  rw [he]
  simp only [rowCols24,List.all_append,rowFast24_00,rowFast24_01,rowFast24_02,rowFast24_03,rowFast24_04,rowFast24_05,rowFast24_06,rowFast24_07,rowFast24_08,rowFast24_09,rowFast24_10,rowFast24_11,rowFast24_12,rowFast24_13,rowFast24_14,rowFast24_15,rowFast24_16,rowFast24_17,Bool.and_self]
theorem rowResidual24 : ∀ j : Fin 90,|scale*q 24 j-(∑ b : Fin 90,U 24 b*U j b)-(if (24:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 24 j (of_decide_eq_true (List.all_eq_true.mp rowFast24 j (List.mem_finRange j)))
theorem rowSym24 : ∀ j : Fin 90,q 24 j=q j 24 := by decide
theorem rowDiff24 : ∀ (j : Fin 90) (v : Fin 5),diff (g (24,j)) v=W 24 v-W j v := by decide
theorem rowCoverage24 : ∀ j : Fin 90,(24,j)∈members (g (24,j)) := by decide
#print axioms rowResidual24
#print axioms rowSym24
#print axioms rowDiff24
#print axioms rowCoverage24
end Stencil90
