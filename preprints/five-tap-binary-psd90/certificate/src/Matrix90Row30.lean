import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols30 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast30_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 30 j)) = true := by decide
theorem rowFast30_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 30 j)) = true := by decide
theorem rowFast30_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 30 j)) = true := by decide
theorem rowFast30_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 30 j)) = true := by decide
theorem rowFast30_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 30 j)) = true := by decide
theorem rowFast30_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 30 j)) = true := by decide
theorem rowFast30_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 30 j)) = true := by decide
theorem rowFast30_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 30 j)) = true := by decide
theorem rowFast30_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 30 j)) = true := by decide
theorem rowFast30_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 30 j)) = true := by decide
theorem rowFast30_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 30 j)) = true := by decide
theorem rowFast30_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 30 j)) = true := by decide
theorem rowFast30_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 30 j)) = true := by decide
theorem rowFast30_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 30 j)) = true := by decide
theorem rowFast30_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 30 j)) = true := by decide
theorem rowFast30_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 30 j)) = true := by decide
theorem rowFast30_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 30 j)) = true := by decide
theorem rowFast30_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 30 j)) = true := by decide
theorem rowFast30 : (List.finRange 90).all (fun j=>decide (resOK 30 j)) = true := by
  have he : List.finRange 90 = rowCols30 := by decide
  rw [he]
  simp only [rowCols30,List.all_append,rowFast30_00,rowFast30_01,rowFast30_02,rowFast30_03,rowFast30_04,rowFast30_05,rowFast30_06,rowFast30_07,rowFast30_08,rowFast30_09,rowFast30_10,rowFast30_11,rowFast30_12,rowFast30_13,rowFast30_14,rowFast30_15,rowFast30_16,rowFast30_17,Bool.and_self]
theorem rowResidual30 : ∀ j : Fin 90,|scale*q 30 j-(∑ b : Fin 90,U 30 b*U j b)-(if (30:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 30 j (of_decide_eq_true (List.all_eq_true.mp rowFast30 j (List.mem_finRange j)))
theorem rowSym30 : ∀ j : Fin 90,q 30 j=q j 30 := by decide
theorem rowDiff30 : ∀ (j : Fin 90) (v : Fin 5),diff (g (30,j)) v=W 30 v-W j v := by decide
theorem rowCoverage30 : ∀ j : Fin 90,(30,j)∈members (g (30,j)) := by decide
#print axioms rowResidual30
#print axioms rowSym30
#print axioms rowDiff30
#print axioms rowCoverage30
end Stencil90
