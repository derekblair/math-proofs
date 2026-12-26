import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols01 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast01_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 1 j)) = true := by decide
theorem rowFast01_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 1 j)) = true := by decide
theorem rowFast01_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 1 j)) = true := by decide
theorem rowFast01_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 1 j)) = true := by decide
theorem rowFast01_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 1 j)) = true := by decide
theorem rowFast01_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 1 j)) = true := by decide
theorem rowFast01_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 1 j)) = true := by decide
theorem rowFast01_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 1 j)) = true := by decide
theorem rowFast01_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 1 j)) = true := by decide
theorem rowFast01_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 1 j)) = true := by decide
theorem rowFast01_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 1 j)) = true := by decide
theorem rowFast01_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 1 j)) = true := by decide
theorem rowFast01_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 1 j)) = true := by decide
theorem rowFast01_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 1 j)) = true := by decide
theorem rowFast01_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 1 j)) = true := by decide
theorem rowFast01_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 1 j)) = true := by decide
theorem rowFast01_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 1 j)) = true := by decide
theorem rowFast01_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 1 j)) = true := by decide
theorem rowFast01 : (List.finRange 90).all (fun j=>decide (resOK 1 j)) = true := by
  have he : List.finRange 90 = rowCols01 := by decide
  rw [he]
  simp only [rowCols01,List.all_append,rowFast01_00,rowFast01_01,rowFast01_02,rowFast01_03,rowFast01_04,rowFast01_05,rowFast01_06,rowFast01_07,rowFast01_08,rowFast01_09,rowFast01_10,rowFast01_11,rowFast01_12,rowFast01_13,rowFast01_14,rowFast01_15,rowFast01_16,rowFast01_17,Bool.and_self]
theorem rowResidual01 : ∀ j : Fin 90,|scale*q 1 j-(∑ b : Fin 90,U 1 b*U j b)-(if (1:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 1 j (of_decide_eq_true (List.all_eq_true.mp rowFast01 j (List.mem_finRange j)))
theorem rowSym01 : ∀ j : Fin 90,q 1 j=q j 1 := by decide
theorem rowDiff01 : ∀ (j : Fin 90) (v : Fin 5),diff (g (1,j)) v=W 1 v-W j v := by decide
theorem rowCoverage01 : ∀ j : Fin 90,(1,j)∈members (g (1,j)) := by decide
#print axioms rowResidual01
#print axioms rowSym01
#print axioms rowDiff01
#print axioms rowCoverage01
end Stencil90
