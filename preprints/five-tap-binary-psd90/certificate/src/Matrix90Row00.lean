import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols00 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast00_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 0 j)) = true := by decide
theorem rowFast00_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 0 j)) = true := by decide
theorem rowFast00_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 0 j)) = true := by decide
theorem rowFast00_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 0 j)) = true := by decide
theorem rowFast00_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 0 j)) = true := by decide
theorem rowFast00_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 0 j)) = true := by decide
theorem rowFast00_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 0 j)) = true := by decide
theorem rowFast00_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 0 j)) = true := by decide
theorem rowFast00_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 0 j)) = true := by decide
theorem rowFast00_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 0 j)) = true := by decide
theorem rowFast00_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 0 j)) = true := by decide
theorem rowFast00_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 0 j)) = true := by decide
theorem rowFast00_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 0 j)) = true := by decide
theorem rowFast00_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 0 j)) = true := by decide
theorem rowFast00_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 0 j)) = true := by decide
theorem rowFast00_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 0 j)) = true := by decide
theorem rowFast00_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 0 j)) = true := by decide
theorem rowFast00_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 0 j)) = true := by decide
theorem rowFast00 : (List.finRange 90).all (fun j=>decide (resOK 0 j)) = true := by
  have he : List.finRange 90 = rowCols00 := by decide
  rw [he]
  simp only [rowCols00,List.all_append,rowFast00_00,rowFast00_01,rowFast00_02,rowFast00_03,rowFast00_04,rowFast00_05,rowFast00_06,rowFast00_07,rowFast00_08,rowFast00_09,rowFast00_10,rowFast00_11,rowFast00_12,rowFast00_13,rowFast00_14,rowFast00_15,rowFast00_16,rowFast00_17,Bool.and_self]
theorem rowResidual00 : ∀ j : Fin 90,|scale*q 0 j-(∑ b : Fin 90,U 0 b*U j b)-(if (0:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 0 j (of_decide_eq_true (List.all_eq_true.mp rowFast00 j (List.mem_finRange j)))
theorem rowSym00 : ∀ j : Fin 90,q 0 j=q j 0 := by decide
theorem rowDiff00 : ∀ (j : Fin 90) (v : Fin 5),diff (g (0,j)) v=W 0 v-W j v := by decide
theorem rowCoverage00 : ∀ j : Fin 90,(0,j)∈members (g (0,j)) := by decide
#print axioms rowResidual00
#print axioms rowSym00
#print axioms rowDiff00
#print axioms rowCoverage00
end Stencil90
