import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols20 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast20_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 20 j)) = true := by decide
theorem rowFast20_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 20 j)) = true := by decide
theorem rowFast20_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 20 j)) = true := by decide
theorem rowFast20_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 20 j)) = true := by decide
theorem rowFast20_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 20 j)) = true := by decide
theorem rowFast20_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 20 j)) = true := by decide
theorem rowFast20_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 20 j)) = true := by decide
theorem rowFast20_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 20 j)) = true := by decide
theorem rowFast20_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 20 j)) = true := by decide
theorem rowFast20_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 20 j)) = true := by decide
theorem rowFast20_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 20 j)) = true := by decide
theorem rowFast20_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 20 j)) = true := by decide
theorem rowFast20_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 20 j)) = true := by decide
theorem rowFast20_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 20 j)) = true := by decide
theorem rowFast20_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 20 j)) = true := by decide
theorem rowFast20_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 20 j)) = true := by decide
theorem rowFast20_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 20 j)) = true := by decide
theorem rowFast20_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 20 j)) = true := by decide
theorem rowFast20 : (List.finRange 90).all (fun j=>decide (resOK 20 j)) = true := by
  have he : List.finRange 90 = rowCols20 := by decide
  rw [he]
  simp only [rowCols20,List.all_append,rowFast20_00,rowFast20_01,rowFast20_02,rowFast20_03,rowFast20_04,rowFast20_05,rowFast20_06,rowFast20_07,rowFast20_08,rowFast20_09,rowFast20_10,rowFast20_11,rowFast20_12,rowFast20_13,rowFast20_14,rowFast20_15,rowFast20_16,rowFast20_17,Bool.and_self]
theorem rowResidual20 : ∀ j : Fin 90,|scale*q 20 j-(∑ b : Fin 90,U 20 b*U j b)-(if (20:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 20 j (of_decide_eq_true (List.all_eq_true.mp rowFast20 j (List.mem_finRange j)))
theorem rowSym20 : ∀ j : Fin 90,q 20 j=q j 20 := by decide
theorem rowDiff20 : ∀ (j : Fin 90) (v : Fin 5),diff (g (20,j)) v=W 20 v-W j v := by decide
theorem rowCoverage20 : ∀ j : Fin 90,(20,j)∈members (g (20,j)) := by decide
#print axioms rowResidual20
#print axioms rowSym20
#print axioms rowDiff20
#print axioms rowCoverage20
end Stencil90
