import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols28 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast28_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 28 j)) = true := by decide
theorem rowFast28_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 28 j)) = true := by decide
theorem rowFast28_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 28 j)) = true := by decide
theorem rowFast28_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 28 j)) = true := by decide
theorem rowFast28_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 28 j)) = true := by decide
theorem rowFast28_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 28 j)) = true := by decide
theorem rowFast28_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 28 j)) = true := by decide
theorem rowFast28_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 28 j)) = true := by decide
theorem rowFast28_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 28 j)) = true := by decide
theorem rowFast28_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 28 j)) = true := by decide
theorem rowFast28_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 28 j)) = true := by decide
theorem rowFast28_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 28 j)) = true := by decide
theorem rowFast28_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 28 j)) = true := by decide
theorem rowFast28_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 28 j)) = true := by decide
theorem rowFast28_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 28 j)) = true := by decide
theorem rowFast28_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 28 j)) = true := by decide
theorem rowFast28_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 28 j)) = true := by decide
theorem rowFast28_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 28 j)) = true := by decide
theorem rowFast28 : (List.finRange 90).all (fun j=>decide (resOK 28 j)) = true := by
  have he : List.finRange 90 = rowCols28 := by decide
  rw [he]
  simp only [rowCols28,List.all_append,rowFast28_00,rowFast28_01,rowFast28_02,rowFast28_03,rowFast28_04,rowFast28_05,rowFast28_06,rowFast28_07,rowFast28_08,rowFast28_09,rowFast28_10,rowFast28_11,rowFast28_12,rowFast28_13,rowFast28_14,rowFast28_15,rowFast28_16,rowFast28_17,Bool.and_self]
theorem rowResidual28 : ∀ j : Fin 90,|scale*q 28 j-(∑ b : Fin 90,U 28 b*U j b)-(if (28:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 28 j (of_decide_eq_true (List.all_eq_true.mp rowFast28 j (List.mem_finRange j)))
theorem rowSym28 : ∀ j : Fin 90,q 28 j=q j 28 := by decide
theorem rowDiff28 : ∀ (j : Fin 90) (v : Fin 5),diff (g (28,j)) v=W 28 v-W j v := by decide
theorem rowCoverage28 : ∀ j : Fin 90,(28,j)∈members (g (28,j)) := by decide
#print axioms rowResidual28
#print axioms rowSym28
#print axioms rowDiff28
#print axioms rowCoverage28
end Stencil90
