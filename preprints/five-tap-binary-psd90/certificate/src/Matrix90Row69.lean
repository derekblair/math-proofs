import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols69 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast69_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 69 j)) = true := by decide
theorem rowFast69_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 69 j)) = true := by decide
theorem rowFast69_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 69 j)) = true := by decide
theorem rowFast69_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 69 j)) = true := by decide
theorem rowFast69_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 69 j)) = true := by decide
theorem rowFast69_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 69 j)) = true := by decide
theorem rowFast69_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 69 j)) = true := by decide
theorem rowFast69_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 69 j)) = true := by decide
theorem rowFast69_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 69 j)) = true := by decide
theorem rowFast69_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 69 j)) = true := by decide
theorem rowFast69_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 69 j)) = true := by decide
theorem rowFast69_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 69 j)) = true := by decide
theorem rowFast69_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 69 j)) = true := by decide
theorem rowFast69_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 69 j)) = true := by decide
theorem rowFast69_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 69 j)) = true := by decide
theorem rowFast69_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 69 j)) = true := by decide
theorem rowFast69_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 69 j)) = true := by decide
theorem rowFast69_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 69 j)) = true := by decide
theorem rowFast69 : (List.finRange 90).all (fun j=>decide (resOK 69 j)) = true := by
  have he : List.finRange 90 = rowCols69 := by decide
  rw [he]
  simp only [rowCols69,List.all_append,rowFast69_00,rowFast69_01,rowFast69_02,rowFast69_03,rowFast69_04,rowFast69_05,rowFast69_06,rowFast69_07,rowFast69_08,rowFast69_09,rowFast69_10,rowFast69_11,rowFast69_12,rowFast69_13,rowFast69_14,rowFast69_15,rowFast69_16,rowFast69_17,Bool.and_self]
theorem rowResidual69 : ∀ j : Fin 90,|scale*q 69 j-(∑ b : Fin 90,U 69 b*U j b)-(if (69:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 69 j (of_decide_eq_true (List.all_eq_true.mp rowFast69 j (List.mem_finRange j)))
theorem rowSym69 : ∀ j : Fin 90,q 69 j=q j 69 := by decide
theorem rowDiff69 : ∀ (j : Fin 90) (v : Fin 5),diff (g (69,j)) v=W 69 v-W j v := by decide
theorem rowCoverage69 : ∀ j : Fin 90,(69,j)∈members (g (69,j)) := by decide
#print axioms rowResidual69
#print axioms rowSym69
#print axioms rowDiff69
#print axioms rowCoverage69
end Stencil90
