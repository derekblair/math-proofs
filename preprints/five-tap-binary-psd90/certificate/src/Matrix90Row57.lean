import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols57 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast57_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 57 j)) = true := by decide
theorem rowFast57_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 57 j)) = true := by decide
theorem rowFast57_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 57 j)) = true := by decide
theorem rowFast57_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 57 j)) = true := by decide
theorem rowFast57_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 57 j)) = true := by decide
theorem rowFast57_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 57 j)) = true := by decide
theorem rowFast57_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 57 j)) = true := by decide
theorem rowFast57_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 57 j)) = true := by decide
theorem rowFast57_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 57 j)) = true := by decide
theorem rowFast57_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 57 j)) = true := by decide
theorem rowFast57_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 57 j)) = true := by decide
theorem rowFast57_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 57 j)) = true := by decide
theorem rowFast57_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 57 j)) = true := by decide
theorem rowFast57_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 57 j)) = true := by decide
theorem rowFast57_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 57 j)) = true := by decide
theorem rowFast57_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 57 j)) = true := by decide
theorem rowFast57_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 57 j)) = true := by decide
theorem rowFast57_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 57 j)) = true := by decide
theorem rowFast57 : (List.finRange 90).all (fun j=>decide (resOK 57 j)) = true := by
  have he : List.finRange 90 = rowCols57 := by decide
  rw [he]
  simp only [rowCols57,List.all_append,rowFast57_00,rowFast57_01,rowFast57_02,rowFast57_03,rowFast57_04,rowFast57_05,rowFast57_06,rowFast57_07,rowFast57_08,rowFast57_09,rowFast57_10,rowFast57_11,rowFast57_12,rowFast57_13,rowFast57_14,rowFast57_15,rowFast57_16,rowFast57_17,Bool.and_self]
theorem rowResidual57 : ∀ j : Fin 90,|scale*q 57 j-(∑ b : Fin 90,U 57 b*U j b)-(if (57:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 57 j (of_decide_eq_true (List.all_eq_true.mp rowFast57 j (List.mem_finRange j)))
theorem rowSym57 : ∀ j : Fin 90,q 57 j=q j 57 := by decide
theorem rowDiff57 : ∀ (j : Fin 90) (v : Fin 5),diff (g (57,j)) v=W 57 v-W j v := by decide
theorem rowCoverage57 : ∀ j : Fin 90,(57,j)∈members (g (57,j)) := by decide
#print axioms rowResidual57
#print axioms rowSym57
#print axioms rowDiff57
#print axioms rowCoverage57
end Stencil90
