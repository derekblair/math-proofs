module

public import K4D9P.BoxF

/-! (4,3) class certificates at Δ = 9, block 21, part d (split of Cls21 for the 1000 MiB cap; packaging only; proofs via K4D9P.classOK_of_classOKF) — rows a ∈ [0, 1, 2, 3, 4, 5] of cls_15_10 (K4D9P.classOK_of_rows). -/

@[expose] public section
namespace K4D9P.L43.Cls
open K4D9C K4D9P

universe u

/-- F = [[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]], e(Q) = 15, need = 28, box 165, residual 40 -/
def R_15_10 : List (List Nat) := [[1, 9, 9, 9], [2, 8, 9, 9], [2, 9, 8, 9], [2, 9, 9, 8], [3, 7, 9, 9], [3, 8, 8, 9], [3, 8, 9, 8], [3, 9, 7, 9], [3, 9, 8, 8], [3, 9, 9, 7], [7, 3, 9, 9], [7, 9, 3, 9], [7, 9, 9, 3], [8, 2, 9, 9], [8, 3, 8, 9], [8, 3, 9, 8], [8, 8, 3, 9], [8, 8, 9, 3], [8, 9, 2, 9], [8, 9, 3, 8], [8, 9, 8, 3], [8, 9, 9, 2], [9, 1, 9, 9], [9, 2, 8, 9], [9, 2, 9, 8], [9, 3, 7, 9], [9, 3, 8, 8], [9, 3, 9, 7], [9, 7, 3, 9], [9, 7, 9, 3], [9, 8, 2, 9], [9, 8, 3, 8], [9, 8, 8, 3], [9, 8, 9, 2], [9, 9, 1, 9], [9, 9, 2, 8], [9, 9, 3, 7], [9, 9, 7, 3], [9, 9, 8, 2], [9, 9, 9, 1]]

theorem row_15_10_0 : rowOK [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] 28 R_15_10 0 = true := by decide +kernel

theorem row_15_10_1 : rowOK [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] 28 R_15_10 1 = true := by decide +kernel

theorem row_15_10_2 : rowOK [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] 28 R_15_10 2 = true := by decide +kernel

theorem row_15_10_3 : rowOK [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] 28 R_15_10 3 = true := by decide +kernel

theorem row_15_10_4 : rowOK [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] 28 R_15_10 4 = true := by decide +kernel

theorem row_15_10_5 : rowOK [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] 28 R_15_10 5 = true := by decide +kernel

end K4D9P.L43.Cls
end
