import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols13 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast13_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 13 j)) = true := by decide
theorem rowFast13_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 13 j)) = true := by decide
theorem rowFast13_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 13 j)) = true := by decide
theorem rowFast13_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 13 j)) = true := by decide
theorem rowFast13_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 13 j)) = true := by decide
theorem rowFast13_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 13 j)) = true := by decide
theorem rowFast13_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 13 j)) = true := by decide
theorem rowFast13_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 13 j)) = true := by decide
theorem rowFast13_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 13 j)) = true := by decide
theorem rowFast13_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 13 j)) = true := by decide
theorem rowFast13_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 13 j)) = true := by decide
theorem rowFast13_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 13 j)) = true := by decide
theorem rowFast13_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 13 j)) = true := by decide
theorem rowFast13_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 13 j)) = true := by decide
theorem rowFast13_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 13 j)) = true := by decide
theorem rowFast13_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 13 j)) = true := by decide
theorem rowFast13_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 13 j)) = true := by decide
theorem rowFast13_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 13 j)) = true := by decide
theorem rowFast13 : (List.finRange 90).all (fun j=>decide (resOK 13 j)) = true := by
  have he : List.finRange 90 = rowCols13 := by decide
  rw [he]
  simp only [rowCols13,List.all_append,rowFast13_00,rowFast13_01,rowFast13_02,rowFast13_03,rowFast13_04,rowFast13_05,rowFast13_06,rowFast13_07,rowFast13_08,rowFast13_09,rowFast13_10,rowFast13_11,rowFast13_12,rowFast13_13,rowFast13_14,rowFast13_15,rowFast13_16,rowFast13_17,Bool.and_self]
theorem rowResidual13 : ∀ j : Fin 90,|scale*q 13 j-(∑ b : Fin 90,U 13 b*U j b)-(if (13:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 13 j (of_decide_eq_true (List.all_eq_true.mp rowFast13 j (List.mem_finRange j)))
theorem rowSym13 : ∀ j : Fin 90,q 13 j=q j 13 := by decide
theorem rowDiff13 : ∀ (j : Fin 90) (v : Fin 5),diff (g (13,j)) v=W 13 v-W j v := by decide
theorem rowCoverage13 : ∀ j : Fin 90,(13,j)∈members (g (13,j)) := by decide
#print axioms rowResidual13
#print axioms rowSym13
#print axioms rowDiff13
#print axioms rowCoverage13
end Stencil90
