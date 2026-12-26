import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols08 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast08_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 8 j)) = true := by decide
theorem rowFast08_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 8 j)) = true := by decide
theorem rowFast08_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 8 j)) = true := by decide
theorem rowFast08_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 8 j)) = true := by decide
theorem rowFast08_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 8 j)) = true := by decide
theorem rowFast08_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 8 j)) = true := by decide
theorem rowFast08_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 8 j)) = true := by decide
theorem rowFast08_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 8 j)) = true := by decide
theorem rowFast08_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 8 j)) = true := by decide
theorem rowFast08_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 8 j)) = true := by decide
theorem rowFast08_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 8 j)) = true := by decide
theorem rowFast08_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 8 j)) = true := by decide
theorem rowFast08_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 8 j)) = true := by decide
theorem rowFast08_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 8 j)) = true := by decide
theorem rowFast08_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 8 j)) = true := by decide
theorem rowFast08_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 8 j)) = true := by decide
theorem rowFast08_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 8 j)) = true := by decide
theorem rowFast08_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 8 j)) = true := by decide
theorem rowFast08 : (List.finRange 90).all (fun j=>decide (resOK 8 j)) = true := by
  have he : List.finRange 90 = rowCols08 := by decide
  rw [he]
  simp only [rowCols08,List.all_append,rowFast08_00,rowFast08_01,rowFast08_02,rowFast08_03,rowFast08_04,rowFast08_05,rowFast08_06,rowFast08_07,rowFast08_08,rowFast08_09,rowFast08_10,rowFast08_11,rowFast08_12,rowFast08_13,rowFast08_14,rowFast08_15,rowFast08_16,rowFast08_17,Bool.and_self]
theorem rowResidual08 : ∀ j : Fin 90,|scale*q 8 j-(∑ b : Fin 90,U 8 b*U j b)-(if (8:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 8 j (of_decide_eq_true (List.all_eq_true.mp rowFast08 j (List.mem_finRange j)))
theorem rowSym08 : ∀ j : Fin 90,q 8 j=q j 8 := by decide
theorem rowDiff08 : ∀ (j : Fin 90) (v : Fin 5),diff (g (8,j)) v=W 8 v-W j v := by decide
theorem rowCoverage08 : ∀ j : Fin 90,(8,j)∈members (g (8,j)) := by decide
#print axioms rowResidual08
#print axioms rowSym08
#print axioms rowDiff08
#print axioms rowCoverage08
end Stencil90
