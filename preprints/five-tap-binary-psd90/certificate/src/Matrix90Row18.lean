import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols18 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast18_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 18 j)) = true := by decide
theorem rowFast18_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 18 j)) = true := by decide
theorem rowFast18_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 18 j)) = true := by decide
theorem rowFast18_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 18 j)) = true := by decide
theorem rowFast18_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 18 j)) = true := by decide
theorem rowFast18_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 18 j)) = true := by decide
theorem rowFast18_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 18 j)) = true := by decide
theorem rowFast18_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 18 j)) = true := by decide
theorem rowFast18_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 18 j)) = true := by decide
theorem rowFast18_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 18 j)) = true := by decide
theorem rowFast18_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 18 j)) = true := by decide
theorem rowFast18_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 18 j)) = true := by decide
theorem rowFast18_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 18 j)) = true := by decide
theorem rowFast18_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 18 j)) = true := by decide
theorem rowFast18_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 18 j)) = true := by decide
theorem rowFast18_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 18 j)) = true := by decide
theorem rowFast18_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 18 j)) = true := by decide
theorem rowFast18_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 18 j)) = true := by decide
theorem rowFast18 : (List.finRange 90).all (fun j=>decide (resOK 18 j)) = true := by
  have he : List.finRange 90 = rowCols18 := by decide
  rw [he]
  simp only [rowCols18,List.all_append,rowFast18_00,rowFast18_01,rowFast18_02,rowFast18_03,rowFast18_04,rowFast18_05,rowFast18_06,rowFast18_07,rowFast18_08,rowFast18_09,rowFast18_10,rowFast18_11,rowFast18_12,rowFast18_13,rowFast18_14,rowFast18_15,rowFast18_16,rowFast18_17,Bool.and_self]
theorem rowResidual18 : ∀ j : Fin 90,|scale*q 18 j-(∑ b : Fin 90,U 18 b*U j b)-(if (18:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 18 j (of_decide_eq_true (List.all_eq_true.mp rowFast18 j (List.mem_finRange j)))
theorem rowSym18 : ∀ j : Fin 90,q 18 j=q j 18 := by decide
theorem rowDiff18 : ∀ (j : Fin 90) (v : Fin 5),diff (g (18,j)) v=W 18 v-W j v := by decide
theorem rowCoverage18 : ∀ j : Fin 90,(18,j)∈members (g (18,j)) := by decide
#print axioms rowResidual18
#print axioms rowSym18
#print axioms rowDiff18
#print axioms rowCoverage18
end Stencil90
