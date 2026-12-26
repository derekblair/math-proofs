import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols45 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast45_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 45 j)) = true := by decide
theorem rowFast45_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 45 j)) = true := by decide
theorem rowFast45_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 45 j)) = true := by decide
theorem rowFast45_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 45 j)) = true := by decide
theorem rowFast45_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 45 j)) = true := by decide
theorem rowFast45_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 45 j)) = true := by decide
theorem rowFast45_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 45 j)) = true := by decide
theorem rowFast45_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 45 j)) = true := by decide
theorem rowFast45_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 45 j)) = true := by decide
theorem rowFast45_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 45 j)) = true := by decide
theorem rowFast45_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 45 j)) = true := by decide
theorem rowFast45_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 45 j)) = true := by decide
theorem rowFast45_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 45 j)) = true := by decide
theorem rowFast45_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 45 j)) = true := by decide
theorem rowFast45_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 45 j)) = true := by decide
theorem rowFast45_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 45 j)) = true := by decide
theorem rowFast45_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 45 j)) = true := by decide
theorem rowFast45_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 45 j)) = true := by decide
theorem rowFast45 : (List.finRange 90).all (fun j=>decide (resOK 45 j)) = true := by
  have he : List.finRange 90 = rowCols45 := by decide
  rw [he]
  simp only [rowCols45,List.all_append,rowFast45_00,rowFast45_01,rowFast45_02,rowFast45_03,rowFast45_04,rowFast45_05,rowFast45_06,rowFast45_07,rowFast45_08,rowFast45_09,rowFast45_10,rowFast45_11,rowFast45_12,rowFast45_13,rowFast45_14,rowFast45_15,rowFast45_16,rowFast45_17,Bool.and_self]
theorem rowResidual45 : ∀ j : Fin 90,|scale*q 45 j-(∑ b : Fin 90,U 45 b*U j b)-(if (45:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 45 j (of_decide_eq_true (List.all_eq_true.mp rowFast45 j (List.mem_finRange j)))
theorem rowSym45 : ∀ j : Fin 90,q 45 j=q j 45 := by decide
theorem rowDiff45 : ∀ (j : Fin 90) (v : Fin 5),diff (g (45,j)) v=W 45 v-W j v := by decide
theorem rowCoverage45 : ∀ j : Fin 90,(45,j)∈members (g (45,j)) := by decide
#print axioms rowResidual45
#print axioms rowSym45
#print axioms rowDiff45
#print axioms rowCoverage45
end Stencil90
