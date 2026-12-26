import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols48 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast48_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 48 j)) = true := by decide
theorem rowFast48_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 48 j)) = true := by decide
theorem rowFast48_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 48 j)) = true := by decide
theorem rowFast48_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 48 j)) = true := by decide
theorem rowFast48_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 48 j)) = true := by decide
theorem rowFast48_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 48 j)) = true := by decide
theorem rowFast48_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 48 j)) = true := by decide
theorem rowFast48_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 48 j)) = true := by decide
theorem rowFast48_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 48 j)) = true := by decide
theorem rowFast48_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 48 j)) = true := by decide
theorem rowFast48_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 48 j)) = true := by decide
theorem rowFast48_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 48 j)) = true := by decide
theorem rowFast48_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 48 j)) = true := by decide
theorem rowFast48_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 48 j)) = true := by decide
theorem rowFast48_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 48 j)) = true := by decide
theorem rowFast48_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 48 j)) = true := by decide
theorem rowFast48_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 48 j)) = true := by decide
theorem rowFast48_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 48 j)) = true := by decide
theorem rowFast48 : (List.finRange 90).all (fun j=>decide (resOK 48 j)) = true := by
  have he : List.finRange 90 = rowCols48 := by decide
  rw [he]
  simp only [rowCols48,List.all_append,rowFast48_00,rowFast48_01,rowFast48_02,rowFast48_03,rowFast48_04,rowFast48_05,rowFast48_06,rowFast48_07,rowFast48_08,rowFast48_09,rowFast48_10,rowFast48_11,rowFast48_12,rowFast48_13,rowFast48_14,rowFast48_15,rowFast48_16,rowFast48_17,Bool.and_self]
theorem rowResidual48 : ∀ j : Fin 90,|scale*q 48 j-(∑ b : Fin 90,U 48 b*U j b)-(if (48:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 48 j (of_decide_eq_true (List.all_eq_true.mp rowFast48 j (List.mem_finRange j)))
theorem rowSym48 : ∀ j : Fin 90,q 48 j=q j 48 := by decide
theorem rowDiff48 : ∀ (j : Fin 90) (v : Fin 5),diff (g (48,j)) v=W 48 v-W j v := by decide
theorem rowCoverage48 : ∀ j : Fin 90,(48,j)∈members (g (48,j)) := by decide
#print axioms rowResidual48
#print axioms rowSym48
#print axioms rowDiff48
#print axioms rowCoverage48
end Stencil90
