import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols83 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast83_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 83 j)) = true := by decide
theorem rowFast83_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 83 j)) = true := by decide
theorem rowFast83_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 83 j)) = true := by decide
theorem rowFast83_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 83 j)) = true := by decide
theorem rowFast83_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 83 j)) = true := by decide
theorem rowFast83_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 83 j)) = true := by decide
theorem rowFast83_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 83 j)) = true := by decide
theorem rowFast83_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 83 j)) = true := by decide
theorem rowFast83_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 83 j)) = true := by decide
theorem rowFast83_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 83 j)) = true := by decide
theorem rowFast83_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 83 j)) = true := by decide
theorem rowFast83_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 83 j)) = true := by decide
theorem rowFast83_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 83 j)) = true := by decide
theorem rowFast83_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 83 j)) = true := by decide
theorem rowFast83_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 83 j)) = true := by decide
theorem rowFast83_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 83 j)) = true := by decide
theorem rowFast83_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 83 j)) = true := by decide
theorem rowFast83_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 83 j)) = true := by decide
theorem rowFast83 : (List.finRange 90).all (fun j=>decide (resOK 83 j)) = true := by
  have he : List.finRange 90 = rowCols83 := by decide
  rw [he]
  simp only [rowCols83,List.all_append,rowFast83_00,rowFast83_01,rowFast83_02,rowFast83_03,rowFast83_04,rowFast83_05,rowFast83_06,rowFast83_07,rowFast83_08,rowFast83_09,rowFast83_10,rowFast83_11,rowFast83_12,rowFast83_13,rowFast83_14,rowFast83_15,rowFast83_16,rowFast83_17,Bool.and_self]
theorem rowResidual83 : ∀ j : Fin 90,|scale*q 83 j-(∑ b : Fin 90,U 83 b*U j b)-(if (83:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 83 j (of_decide_eq_true (List.all_eq_true.mp rowFast83 j (List.mem_finRange j)))
theorem rowSym83 : ∀ j : Fin 90,q 83 j=q j 83 := by decide
theorem rowDiff83 : ∀ (j : Fin 90) (v : Fin 5),diff (g (83,j)) v=W 83 v-W j v := by decide
theorem rowCoverage83 : ∀ j : Fin 90,(83,j)∈members (g (83,j)) := by decide
#print axioms rowResidual83
#print axioms rowSym83
#print axioms rowDiff83
#print axioms rowCoverage83
end Stencil90
