import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols76 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast76_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 76 j)) = true := by decide
theorem rowFast76_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 76 j)) = true := by decide
theorem rowFast76_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 76 j)) = true := by decide
theorem rowFast76_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 76 j)) = true := by decide
theorem rowFast76_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 76 j)) = true := by decide
theorem rowFast76_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 76 j)) = true := by decide
theorem rowFast76_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 76 j)) = true := by decide
theorem rowFast76_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 76 j)) = true := by decide
theorem rowFast76_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 76 j)) = true := by decide
theorem rowFast76_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 76 j)) = true := by decide
theorem rowFast76_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 76 j)) = true := by decide
theorem rowFast76_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 76 j)) = true := by decide
theorem rowFast76_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 76 j)) = true := by decide
theorem rowFast76_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 76 j)) = true := by decide
theorem rowFast76_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 76 j)) = true := by decide
theorem rowFast76_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 76 j)) = true := by decide
theorem rowFast76_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 76 j)) = true := by decide
theorem rowFast76_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 76 j)) = true := by decide
theorem rowFast76 : (List.finRange 90).all (fun j=>decide (resOK 76 j)) = true := by
  have he : List.finRange 90 = rowCols76 := by decide
  rw [he]
  simp only [rowCols76,List.all_append,rowFast76_00,rowFast76_01,rowFast76_02,rowFast76_03,rowFast76_04,rowFast76_05,rowFast76_06,rowFast76_07,rowFast76_08,rowFast76_09,rowFast76_10,rowFast76_11,rowFast76_12,rowFast76_13,rowFast76_14,rowFast76_15,rowFast76_16,rowFast76_17,Bool.and_self]
theorem rowResidual76 : ∀ j : Fin 90,|scale*q 76 j-(∑ b : Fin 90,U 76 b*U j b)-(if (76:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 76 j (of_decide_eq_true (List.all_eq_true.mp rowFast76 j (List.mem_finRange j)))
theorem rowSym76 : ∀ j : Fin 90,q 76 j=q j 76 := by decide
theorem rowDiff76 : ∀ (j : Fin 90) (v : Fin 5),diff (g (76,j)) v=W 76 v-W j v := by decide
theorem rowCoverage76 : ∀ j : Fin 90,(76,j)∈members (g (76,j)) := by decide
#print axioms rowResidual76
#print axioms rowSym76
#print axioms rowDiff76
#print axioms rowCoverage76
end Stencil90
