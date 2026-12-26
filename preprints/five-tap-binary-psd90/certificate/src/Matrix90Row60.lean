import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols60 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast60_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 60 j)) = true := by decide
theorem rowFast60_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 60 j)) = true := by decide
theorem rowFast60_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 60 j)) = true := by decide
theorem rowFast60_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 60 j)) = true := by decide
theorem rowFast60_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 60 j)) = true := by decide
theorem rowFast60_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 60 j)) = true := by decide
theorem rowFast60_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 60 j)) = true := by decide
theorem rowFast60_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 60 j)) = true := by decide
theorem rowFast60_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 60 j)) = true := by decide
theorem rowFast60_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 60 j)) = true := by decide
theorem rowFast60_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 60 j)) = true := by decide
theorem rowFast60_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 60 j)) = true := by decide
theorem rowFast60_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 60 j)) = true := by decide
theorem rowFast60_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 60 j)) = true := by decide
theorem rowFast60_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 60 j)) = true := by decide
theorem rowFast60_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 60 j)) = true := by decide
theorem rowFast60_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 60 j)) = true := by decide
theorem rowFast60_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 60 j)) = true := by decide
theorem rowFast60 : (List.finRange 90).all (fun j=>decide (resOK 60 j)) = true := by
  have he : List.finRange 90 = rowCols60 := by decide
  rw [he]
  simp only [rowCols60,List.all_append,rowFast60_00,rowFast60_01,rowFast60_02,rowFast60_03,rowFast60_04,rowFast60_05,rowFast60_06,rowFast60_07,rowFast60_08,rowFast60_09,rowFast60_10,rowFast60_11,rowFast60_12,rowFast60_13,rowFast60_14,rowFast60_15,rowFast60_16,rowFast60_17,Bool.and_self]
theorem rowResidual60 : ∀ j : Fin 90,|scale*q 60 j-(∑ b : Fin 90,U 60 b*U j b)-(if (60:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 60 j (of_decide_eq_true (List.all_eq_true.mp rowFast60 j (List.mem_finRange j)))
theorem rowSym60 : ∀ j : Fin 90,q 60 j=q j 60 := by decide
theorem rowDiff60 : ∀ (j : Fin 90) (v : Fin 5),diff (g (60,j)) v=W 60 v-W j v := by decide
theorem rowCoverage60 : ∀ j : Fin 90,(60,j)∈members (g (60,j)) := by decide
#print axioms rowResidual60
#print axioms rowSym60
#print axioms rowDiff60
#print axioms rowCoverage60
end Stencil90
