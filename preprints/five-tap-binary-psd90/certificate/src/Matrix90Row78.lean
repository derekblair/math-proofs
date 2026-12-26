import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols78 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast78_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 78 j)) = true := by decide
theorem rowFast78_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 78 j)) = true := by decide
theorem rowFast78_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 78 j)) = true := by decide
theorem rowFast78_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 78 j)) = true := by decide
theorem rowFast78_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 78 j)) = true := by decide
theorem rowFast78_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 78 j)) = true := by decide
theorem rowFast78_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 78 j)) = true := by decide
theorem rowFast78_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 78 j)) = true := by decide
theorem rowFast78_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 78 j)) = true := by decide
theorem rowFast78_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 78 j)) = true := by decide
theorem rowFast78_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 78 j)) = true := by decide
theorem rowFast78_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 78 j)) = true := by decide
theorem rowFast78_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 78 j)) = true := by decide
theorem rowFast78_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 78 j)) = true := by decide
theorem rowFast78_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 78 j)) = true := by decide
theorem rowFast78_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 78 j)) = true := by decide
theorem rowFast78_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 78 j)) = true := by decide
theorem rowFast78_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 78 j)) = true := by decide
theorem rowFast78 : (List.finRange 90).all (fun j=>decide (resOK 78 j)) = true := by
  have he : List.finRange 90 = rowCols78 := by decide
  rw [he]
  simp only [rowCols78,List.all_append,rowFast78_00,rowFast78_01,rowFast78_02,rowFast78_03,rowFast78_04,rowFast78_05,rowFast78_06,rowFast78_07,rowFast78_08,rowFast78_09,rowFast78_10,rowFast78_11,rowFast78_12,rowFast78_13,rowFast78_14,rowFast78_15,rowFast78_16,rowFast78_17,Bool.and_self]
theorem rowResidual78 : ∀ j : Fin 90,|scale*q 78 j-(∑ b : Fin 90,U 78 b*U j b)-(if (78:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 78 j (of_decide_eq_true (List.all_eq_true.mp rowFast78 j (List.mem_finRange j)))
theorem rowSym78 : ∀ j : Fin 90,q 78 j=q j 78 := by decide
theorem rowDiff78 : ∀ (j : Fin 90) (v : Fin 5),diff (g (78,j)) v=W 78 v-W j v := by decide
theorem rowCoverage78 : ∀ j : Fin 90,(78,j)∈members (g (78,j)) := by decide
#print axioms rowResidual78
#print axioms rowSym78
#print axioms rowDiff78
#print axioms rowCoverage78
end Stencil90
