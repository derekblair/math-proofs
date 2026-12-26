import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols63 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast63_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 63 j)) = true := by decide
theorem rowFast63_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 63 j)) = true := by decide
theorem rowFast63_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 63 j)) = true := by decide
theorem rowFast63_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 63 j)) = true := by decide
theorem rowFast63_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 63 j)) = true := by decide
theorem rowFast63_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 63 j)) = true := by decide
theorem rowFast63_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 63 j)) = true := by decide
theorem rowFast63_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 63 j)) = true := by decide
theorem rowFast63_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 63 j)) = true := by decide
theorem rowFast63_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 63 j)) = true := by decide
theorem rowFast63_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 63 j)) = true := by decide
theorem rowFast63_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 63 j)) = true := by decide
theorem rowFast63_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 63 j)) = true := by decide
theorem rowFast63_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 63 j)) = true := by decide
theorem rowFast63_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 63 j)) = true := by decide
theorem rowFast63_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 63 j)) = true := by decide
theorem rowFast63_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 63 j)) = true := by decide
theorem rowFast63_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 63 j)) = true := by decide
theorem rowFast63 : (List.finRange 90).all (fun j=>decide (resOK 63 j)) = true := by
  have he : List.finRange 90 = rowCols63 := by decide
  rw [he]
  simp only [rowCols63,List.all_append,rowFast63_00,rowFast63_01,rowFast63_02,rowFast63_03,rowFast63_04,rowFast63_05,rowFast63_06,rowFast63_07,rowFast63_08,rowFast63_09,rowFast63_10,rowFast63_11,rowFast63_12,rowFast63_13,rowFast63_14,rowFast63_15,rowFast63_16,rowFast63_17,Bool.and_self]
theorem rowResidual63 : ∀ j : Fin 90,|scale*q 63 j-(∑ b : Fin 90,U 63 b*U j b)-(if (63:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 63 j (of_decide_eq_true (List.all_eq_true.mp rowFast63 j (List.mem_finRange j)))
theorem rowSym63 : ∀ j : Fin 90,q 63 j=q j 63 := by decide
theorem rowDiff63 : ∀ (j : Fin 90) (v : Fin 5),diff (g (63,j)) v=W 63 v-W j v := by decide
theorem rowCoverage63 : ∀ j : Fin 90,(63,j)∈members (g (63,j)) := by decide
#print axioms rowResidual63
#print axioms rowSym63
#print axioms rowDiff63
#print axioms rowCoverage63
end Stencil90
