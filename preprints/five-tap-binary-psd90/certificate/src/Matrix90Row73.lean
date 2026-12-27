import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols73 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast73_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 73 j)) = true := by decide
theorem rowFast73_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 73 j)) = true := by decide
theorem rowFast73_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 73 j)) = true := by decide
theorem rowFast73_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 73 j)) = true := by decide
theorem rowFast73_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 73 j)) = true := by decide
theorem rowFast73_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 73 j)) = true := by decide
theorem rowFast73_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 73 j)) = true := by decide
theorem rowFast73_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 73 j)) = true := by decide
theorem rowFast73_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 73 j)) = true := by decide
theorem rowFast73_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 73 j)) = true := by decide
theorem rowFast73_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 73 j)) = true := by decide
theorem rowFast73_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 73 j)) = true := by decide
theorem rowFast73_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 73 j)) = true := by decide
theorem rowFast73_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 73 j)) = true := by decide
theorem rowFast73_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 73 j)) = true := by decide
theorem rowFast73_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 73 j)) = true := by decide
theorem rowFast73_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 73 j)) = true := by decide
theorem rowFast73_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 73 j)) = true := by decide
theorem rowFast73 : (List.finRange 90).all (fun j=>decide (resOK 73 j)) = true := by
  have he : List.finRange 90 = rowCols73 := by decide
  rw [he]
  simp only [rowCols73,List.all_append,rowFast73_00,rowFast73_01,rowFast73_02,rowFast73_03,rowFast73_04,rowFast73_05,rowFast73_06,rowFast73_07,rowFast73_08,rowFast73_09,rowFast73_10,rowFast73_11,rowFast73_12,rowFast73_13,rowFast73_14,rowFast73_15,rowFast73_16,rowFast73_17,Bool.and_self]
theorem rowResidual73 : ∀ j : Fin 90,|scale*q 73 j-(∑ b : Fin 90,U 73 b*U j b)-(if (73:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 73 j (of_decide_eq_true (List.all_eq_true.mp rowFast73 j (List.mem_finRange j)))
theorem rowSym73 : ∀ j : Fin 90,q 73 j=q j 73 := by decide
theorem rowDiff73 : ∀ (j : Fin 90) (v : Fin 5),diff (g (73,j)) v=W 73 v-W j v := by decide
theorem rowCoverage73 : ∀ j : Fin 90,(73,j)∈members (g (73,j)) := by decide
#print axioms rowResidual73
#print axioms rowSym73
#print axioms rowDiff73
#print axioms rowCoverage73
end Stencil90
