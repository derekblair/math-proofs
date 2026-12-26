import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols46 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast46_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 46 j)) = true := by decide
theorem rowFast46_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 46 j)) = true := by decide
theorem rowFast46_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 46 j)) = true := by decide
theorem rowFast46_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 46 j)) = true := by decide
theorem rowFast46_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 46 j)) = true := by decide
theorem rowFast46_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 46 j)) = true := by decide
theorem rowFast46_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 46 j)) = true := by decide
theorem rowFast46_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 46 j)) = true := by decide
theorem rowFast46_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 46 j)) = true := by decide
theorem rowFast46_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 46 j)) = true := by decide
theorem rowFast46_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 46 j)) = true := by decide
theorem rowFast46_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 46 j)) = true := by decide
theorem rowFast46_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 46 j)) = true := by decide
theorem rowFast46_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 46 j)) = true := by decide
theorem rowFast46_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 46 j)) = true := by decide
theorem rowFast46_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 46 j)) = true := by decide
theorem rowFast46_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 46 j)) = true := by decide
theorem rowFast46_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 46 j)) = true := by decide
theorem rowFast46 : (List.finRange 90).all (fun j=>decide (resOK 46 j)) = true := by
  have he : List.finRange 90 = rowCols46 := by decide
  rw [he]
  simp only [rowCols46,List.all_append,rowFast46_00,rowFast46_01,rowFast46_02,rowFast46_03,rowFast46_04,rowFast46_05,rowFast46_06,rowFast46_07,rowFast46_08,rowFast46_09,rowFast46_10,rowFast46_11,rowFast46_12,rowFast46_13,rowFast46_14,rowFast46_15,rowFast46_16,rowFast46_17,Bool.and_self]
theorem rowResidual46 : ∀ j : Fin 90,|scale*q 46 j-(∑ b : Fin 90,U 46 b*U j b)-(if (46:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 46 j (of_decide_eq_true (List.all_eq_true.mp rowFast46 j (List.mem_finRange j)))
theorem rowSym46 : ∀ j : Fin 90,q 46 j=q j 46 := by decide
theorem rowDiff46 : ∀ (j : Fin 90) (v : Fin 5),diff (g (46,j)) v=W 46 v-W j v := by decide
theorem rowCoverage46 : ∀ j : Fin 90,(46,j)∈members (g (46,j)) := by decide
#print axioms rowResidual46
#print axioms rowSym46
#print axioms rowDiff46
#print axioms rowCoverage46
end Stencil90
