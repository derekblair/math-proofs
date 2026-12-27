import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols87 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast87_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 87 j)) = true := by decide
theorem rowFast87_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 87 j)) = true := by decide
theorem rowFast87_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 87 j)) = true := by decide
theorem rowFast87_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 87 j)) = true := by decide
theorem rowFast87_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 87 j)) = true := by decide
theorem rowFast87_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 87 j)) = true := by decide
theorem rowFast87_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 87 j)) = true := by decide
theorem rowFast87_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 87 j)) = true := by decide
theorem rowFast87_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 87 j)) = true := by decide
theorem rowFast87_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 87 j)) = true := by decide
theorem rowFast87_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 87 j)) = true := by decide
theorem rowFast87_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 87 j)) = true := by decide
theorem rowFast87_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 87 j)) = true := by decide
theorem rowFast87_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 87 j)) = true := by decide
theorem rowFast87_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 87 j)) = true := by decide
theorem rowFast87_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 87 j)) = true := by decide
theorem rowFast87_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 87 j)) = true := by decide
theorem rowFast87_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 87 j)) = true := by decide
theorem rowFast87 : (List.finRange 90).all (fun j=>decide (resOK 87 j)) = true := by
  have he : List.finRange 90 = rowCols87 := by decide
  rw [he]
  simp only [rowCols87,List.all_append,rowFast87_00,rowFast87_01,rowFast87_02,rowFast87_03,rowFast87_04,rowFast87_05,rowFast87_06,rowFast87_07,rowFast87_08,rowFast87_09,rowFast87_10,rowFast87_11,rowFast87_12,rowFast87_13,rowFast87_14,rowFast87_15,rowFast87_16,rowFast87_17,Bool.and_self]
theorem rowResidual87 : ∀ j : Fin 90,|scale*q 87 j-(∑ b : Fin 90,U 87 b*U j b)-(if (87:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 87 j (of_decide_eq_true (List.all_eq_true.mp rowFast87 j (List.mem_finRange j)))
theorem rowSym87 : ∀ j : Fin 90,q 87 j=q j 87 := by decide
theorem rowDiff87 : ∀ (j : Fin 90) (v : Fin 5),diff (g (87,j)) v=W 87 v-W j v := by decide
theorem rowCoverage87 : ∀ j : Fin 90,(87,j)∈members (g (87,j)) := by decide
#print axioms rowResidual87
#print axioms rowSym87
#print axioms rowDiff87
#print axioms rowCoverage87
end Stencil90
