import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols47 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast47_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 47 j)) = true := by decide
theorem rowFast47_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 47 j)) = true := by decide
theorem rowFast47_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 47 j)) = true := by decide
theorem rowFast47_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 47 j)) = true := by decide
theorem rowFast47_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 47 j)) = true := by decide
theorem rowFast47_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 47 j)) = true := by decide
theorem rowFast47_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 47 j)) = true := by decide
theorem rowFast47_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 47 j)) = true := by decide
theorem rowFast47_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 47 j)) = true := by decide
theorem rowFast47_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 47 j)) = true := by decide
theorem rowFast47_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 47 j)) = true := by decide
theorem rowFast47_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 47 j)) = true := by decide
theorem rowFast47_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 47 j)) = true := by decide
theorem rowFast47_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 47 j)) = true := by decide
theorem rowFast47_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 47 j)) = true := by decide
theorem rowFast47_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 47 j)) = true := by decide
theorem rowFast47_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 47 j)) = true := by decide
theorem rowFast47_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 47 j)) = true := by decide
theorem rowFast47 : (List.finRange 90).all (fun j=>decide (resOK 47 j)) = true := by
  have he : List.finRange 90 = rowCols47 := by decide
  rw [he]
  simp only [rowCols47,List.all_append,rowFast47_00,rowFast47_01,rowFast47_02,rowFast47_03,rowFast47_04,rowFast47_05,rowFast47_06,rowFast47_07,rowFast47_08,rowFast47_09,rowFast47_10,rowFast47_11,rowFast47_12,rowFast47_13,rowFast47_14,rowFast47_15,rowFast47_16,rowFast47_17,Bool.and_self]
theorem rowResidual47 : ∀ j : Fin 90,|scale*q 47 j-(∑ b : Fin 90,U 47 b*U j b)-(if (47:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 47 j (of_decide_eq_true (List.all_eq_true.mp rowFast47 j (List.mem_finRange j)))
theorem rowSym47 : ∀ j : Fin 90,q 47 j=q j 47 := by decide
theorem rowDiff47 : ∀ (j : Fin 90) (v : Fin 5),diff (g (47,j)) v=W 47 v-W j v := by decide
theorem rowCoverage47 : ∀ j : Fin 90,(47,j)∈members (g (47,j)) := by decide
#print axioms rowResidual47
#print axioms rowSym47
#print axioms rowDiff47
#print axioms rowCoverage47
end Stencil90
