import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols34 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast34_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 34 j)) = true := by decide
theorem rowFast34_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 34 j)) = true := by decide
theorem rowFast34_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 34 j)) = true := by decide
theorem rowFast34_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 34 j)) = true := by decide
theorem rowFast34_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 34 j)) = true := by decide
theorem rowFast34_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 34 j)) = true := by decide
theorem rowFast34_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 34 j)) = true := by decide
theorem rowFast34_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 34 j)) = true := by decide
theorem rowFast34_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 34 j)) = true := by decide
theorem rowFast34_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 34 j)) = true := by decide
theorem rowFast34_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 34 j)) = true := by decide
theorem rowFast34_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 34 j)) = true := by decide
theorem rowFast34_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 34 j)) = true := by decide
theorem rowFast34_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 34 j)) = true := by decide
theorem rowFast34_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 34 j)) = true := by decide
theorem rowFast34_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 34 j)) = true := by decide
theorem rowFast34_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 34 j)) = true := by decide
theorem rowFast34_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 34 j)) = true := by decide
theorem rowFast34 : (List.finRange 90).all (fun j=>decide (resOK 34 j)) = true := by
  have he : List.finRange 90 = rowCols34 := by decide
  rw [he]
  simp only [rowCols34,List.all_append,rowFast34_00,rowFast34_01,rowFast34_02,rowFast34_03,rowFast34_04,rowFast34_05,rowFast34_06,rowFast34_07,rowFast34_08,rowFast34_09,rowFast34_10,rowFast34_11,rowFast34_12,rowFast34_13,rowFast34_14,rowFast34_15,rowFast34_16,rowFast34_17,Bool.and_self]
theorem rowResidual34 : ∀ j : Fin 90,|scale*q 34 j-(∑ b : Fin 90,U 34 b*U j b)-(if (34:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 34 j (of_decide_eq_true (List.all_eq_true.mp rowFast34 j (List.mem_finRange j)))
theorem rowSym34 : ∀ j : Fin 90,q 34 j=q j 34 := by decide
theorem rowDiff34 : ∀ (j : Fin 90) (v : Fin 5),diff (g (34,j)) v=W 34 v-W j v := by decide
theorem rowCoverage34 : ∀ j : Fin 90,(34,j)∈members (g (34,j)) := by decide
#print axioms rowResidual34
#print axioms rowSym34
#print axioms rowDiff34
#print axioms rowCoverage34
end Stencil90
