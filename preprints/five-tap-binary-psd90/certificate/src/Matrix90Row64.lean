import Matrix90Dot
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rowCols64 : List (Fin 90) := [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89]
theorem rowFast64_00 : ([0, 1, 2, 3, 4] : List (Fin 90)).all (fun j=>decide (resOK 64 j)) = true := by decide
theorem rowFast64_01 : ([5, 6, 7, 8, 9] : List (Fin 90)).all (fun j=>decide (resOK 64 j)) = true := by decide
theorem rowFast64_02 : ([10, 11, 12, 13, 14] : List (Fin 90)).all (fun j=>decide (resOK 64 j)) = true := by decide
theorem rowFast64_03 : ([15, 16, 17, 18, 19] : List (Fin 90)).all (fun j=>decide (resOK 64 j)) = true := by decide
theorem rowFast64_04 : ([20, 21, 22, 23, 24] : List (Fin 90)).all (fun j=>decide (resOK 64 j)) = true := by decide
theorem rowFast64_05 : ([25, 26, 27, 28, 29] : List (Fin 90)).all (fun j=>decide (resOK 64 j)) = true := by decide
theorem rowFast64_06 : ([30, 31, 32, 33, 34] : List (Fin 90)).all (fun j=>decide (resOK 64 j)) = true := by decide
theorem rowFast64_07 : ([35, 36, 37, 38, 39] : List (Fin 90)).all (fun j=>decide (resOK 64 j)) = true := by decide
theorem rowFast64_08 : ([40, 41, 42, 43, 44] : List (Fin 90)).all (fun j=>decide (resOK 64 j)) = true := by decide
theorem rowFast64_09 : ([45, 46, 47, 48, 49] : List (Fin 90)).all (fun j=>decide (resOK 64 j)) = true := by decide
theorem rowFast64_10 : ([50, 51, 52, 53, 54] : List (Fin 90)).all (fun j=>decide (resOK 64 j)) = true := by decide
theorem rowFast64_11 : ([55, 56, 57, 58, 59] : List (Fin 90)).all (fun j=>decide (resOK 64 j)) = true := by decide
theorem rowFast64_12 : ([60, 61, 62, 63, 64] : List (Fin 90)).all (fun j=>decide (resOK 64 j)) = true := by decide
theorem rowFast64_13 : ([65, 66, 67, 68, 69] : List (Fin 90)).all (fun j=>decide (resOK 64 j)) = true := by decide
theorem rowFast64_14 : ([70, 71, 72, 73, 74] : List (Fin 90)).all (fun j=>decide (resOK 64 j)) = true := by decide
theorem rowFast64_15 : ([75, 76, 77, 78, 79] : List (Fin 90)).all (fun j=>decide (resOK 64 j)) = true := by decide
theorem rowFast64_16 : ([80, 81, 82, 83, 84] : List (Fin 90)).all (fun j=>decide (resOK 64 j)) = true := by decide
theorem rowFast64_17 : ([85, 86, 87, 88, 89] : List (Fin 90)).all (fun j=>decide (resOK 64 j)) = true := by decide
theorem rowFast64 : (List.finRange 90).all (fun j=>decide (resOK 64 j)) = true := by
  have he : List.finRange 90 = rowCols64 := by decide
  rw [he]
  simp only [rowCols64,List.all_append,rowFast64_00,rowFast64_01,rowFast64_02,rowFast64_03,rowFast64_04,rowFast64_05,rowFast64_06,rowFast64_07,rowFast64_08,rowFast64_09,rowFast64_10,rowFast64_11,rowFast64_12,rowFast64_13,rowFast64_14,rowFast64_15,rowFast64_16,rowFast64_17,Bool.and_self]
theorem rowResidual64 : ∀ j : Fin 90,|scale*q 64 j-(∑ b : Fin 90,U 64 b*U j b)-(if (64:Fin 90)=j then delta else 0)|≤c := by
  intro j
  exact resOK_imp 64 j (of_decide_eq_true (List.all_eq_true.mp rowFast64 j (List.mem_finRange j)))
theorem rowSym64 : ∀ j : Fin 90,q 64 j=q j 64 := by decide
theorem rowDiff64 : ∀ (j : Fin 90) (v : Fin 5),diff (g (64,j)) v=W 64 v-W j v := by decide
theorem rowCoverage64 : ∀ j : Fin 90,(64,j)∈members (g (64,j)) := by decide
#print axioms rowResidual64
#print axioms rowSym64
#print axioms rowDiff64
#print axioms rowCoverage64
end Stencil90
