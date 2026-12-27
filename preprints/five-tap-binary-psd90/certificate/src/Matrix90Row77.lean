import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols77 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast77_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 77 j)) = true := by decide
theorem rowFast77_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 77 j)) = true := by decide
theorem rowFast77_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 77 j)) = true := by decide
theorem rowFast77_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 77 j)) = true := by decide
theorem rowFast77_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 77 j)) = true := by decide
theorem rowFast77_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 77 j)) = true := by decide
theorem rowFast77_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 77 j)) = true := by decide
theorem rowFast77_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 77 j)) = true := by decide
theorem rowFast77_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 77 j)) = true := by decide
theorem rowFast77_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 77 j)) = true := by decide
theorem rowFast77_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 77 j)) = true := by decide
theorem rowFast77_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 77 j)) = true := by decide
theorem rowFast77_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 77 j)) = true := by decide
theorem rowFast77_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 77 j)) = true := by decide
theorem rowFast77_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 77 j)) = true := by decide
theorem rowFast77_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 77 j)) = true := by decide
theorem rowFast77_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 77 j)) = true := by decide
theorem rowFast77_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 77 j)) = true := by decide
theorem rowFast77 : (List.finRange 90).all (fun j=>decide (resOK 77 j)) = true := by
  have he : List.finRange 90 = rowCols77 := by decide
  rw [he]
  simp only [rowCols77,List.all_append,rowFast77_00,rowFast77_01,rowFast77_02,rowFast77_03,rowFast77_04,rowFast77_05,rowFast77_06,rowFast77_07,rowFast77_08,rowFast77_09,rowFast77_10,rowFast77_11,rowFast77_12,rowFast77_13,rowFast77_14,rowFast77_15,rowFast77_16,rowFast77_17,Bool.and_self]
theorem rowResidual77 : ∀ j : Fin 90,|scale*q 77 j-(∑ b : Fin 90,U 77 b*U j b)-(if (77:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 77 j (of_decide_eq_true (List.all_eq_true.mp rowFast77 j (List.mem_finRange j)))
theorem rowSym77 : ∀ j : Fin 90,q 77 j=q j 77 := by decide
theorem rowDiff77 : ∀ (j : Fin 90) (v : Fin 5),diff (g (77,j)) v=W 77 v-W j v := by decide
theorem rowCoverage77 : ∀ j : Fin 90,(77,j)∈members (g (77,j)) := by decide
#print axioms rowResidual77
#print axioms rowSym77
#print axioms rowDiff77
#print axioms rowCoverage77
end Stencil90
