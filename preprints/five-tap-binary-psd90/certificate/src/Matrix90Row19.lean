import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols19 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast19_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 19 j)) = true := by decide
theorem rowFast19_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 19 j)) = true := by decide
theorem rowFast19_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 19 j)) = true := by decide
theorem rowFast19_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 19 j)) = true := by decide
theorem rowFast19_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 19 j)) = true := by decide
theorem rowFast19_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 19 j)) = true := by decide
theorem rowFast19_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 19 j)) = true := by decide
theorem rowFast19_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 19 j)) = true := by decide
theorem rowFast19_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 19 j)) = true := by decide
theorem rowFast19_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 19 j)) = true := by decide
theorem rowFast19_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 19 j)) = true := by decide
theorem rowFast19_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 19 j)) = true := by decide
theorem rowFast19_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 19 j)) = true := by decide
theorem rowFast19_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 19 j)) = true := by decide
theorem rowFast19_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 19 j)) = true := by decide
theorem rowFast19_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 19 j)) = true := by decide
theorem rowFast19_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 19 j)) = true := by decide
theorem rowFast19_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 19 j)) = true := by decide
theorem rowFast19 : (List.finRange 90).all (fun j=>decide (resOK 19 j)) = true := by
  have he : List.finRange 90 = rowCols19 := by decide
  rw [he]
  simp only [rowCols19,List.all_append,rowFast19_00,rowFast19_01,rowFast19_02,rowFast19_03,rowFast19_04,rowFast19_05,rowFast19_06,rowFast19_07,rowFast19_08,rowFast19_09,rowFast19_10,rowFast19_11,rowFast19_12,rowFast19_13,rowFast19_14,rowFast19_15,rowFast19_16,rowFast19_17,Bool.and_self]
theorem rowResidual19 : ∀ j : Fin 90,|scale*q 19 j-(∑ b : Fin 90,U 19 b*U j b)-(if (19:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 19 j (of_decide_eq_true (List.all_eq_true.mp rowFast19 j (List.mem_finRange j)))
theorem rowSym19 : ∀ j : Fin 90,q 19 j=q j 19 := by decide
theorem rowDiff19 : ∀ (j : Fin 90) (v : Fin 5),diff (g (19,j)) v=W 19 v-W j v := by decide
theorem rowCoverage19 : ∀ j : Fin 90,(19,j)∈members (g (19,j)) := by decide
#print axioms rowResidual19
#print axioms rowSym19
#print axioms rowDiff19
#print axioms rowCoverage19
end Stencil90
