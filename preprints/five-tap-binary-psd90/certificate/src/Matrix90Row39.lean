import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols39 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast39_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 39 j)) = true := by decide
theorem rowFast39_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 39 j)) = true := by decide
theorem rowFast39_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 39 j)) = true := by decide
theorem rowFast39_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 39 j)) = true := by decide
theorem rowFast39_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 39 j)) = true := by decide
theorem rowFast39_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 39 j)) = true := by decide
theorem rowFast39_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 39 j)) = true := by decide
theorem rowFast39_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 39 j)) = true := by decide
theorem rowFast39_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 39 j)) = true := by decide
theorem rowFast39_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 39 j)) = true := by decide
theorem rowFast39_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 39 j)) = true := by decide
theorem rowFast39_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 39 j)) = true := by decide
theorem rowFast39_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 39 j)) = true := by decide
theorem rowFast39_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 39 j)) = true := by decide
theorem rowFast39_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 39 j)) = true := by decide
theorem rowFast39_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 39 j)) = true := by decide
theorem rowFast39_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 39 j)) = true := by decide
theorem rowFast39_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 39 j)) = true := by decide
theorem rowFast39 : (List.finRange 90).all (fun j=>decide (resOK 39 j)) = true := by
  have he : List.finRange 90 = rowCols39 := by decide
  rw [he]
  simp only [rowCols39,List.all_append,rowFast39_00,rowFast39_01,rowFast39_02,rowFast39_03,rowFast39_04,rowFast39_05,rowFast39_06,rowFast39_07,rowFast39_08,rowFast39_09,rowFast39_10,rowFast39_11,rowFast39_12,rowFast39_13,rowFast39_14,rowFast39_15,rowFast39_16,rowFast39_17,Bool.and_self]
theorem rowResidual39 : ∀ j : Fin 90,|scale*q 39 j-(∑ b : Fin 90,U 39 b*U j b)-(if (39:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 39 j (of_decide_eq_true (List.all_eq_true.mp rowFast39 j (List.mem_finRange j)))
theorem rowSym39 : ∀ j : Fin 90,q 39 j=q j 39 := by decide
theorem rowDiff39 : ∀ (j : Fin 90) (v : Fin 5),diff (g (39,j)) v=W 39 v-W j v := by decide
theorem rowCoverage39 : ∀ j : Fin 90,(39,j)∈members (g (39,j)) := by decide
#print axioms rowResidual39
#print axioms rowSym39
#print axioms rowDiff39
#print axioms rowCoverage39
end Stencil90
