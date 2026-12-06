module

public import K4D9P.BoxF
public import K4D9P.L43.Cls21dR0

/-! (4,3) class certificates at Δ = 9, block 21, part d (split of Cls21 for the 1000 MiB cap; packaging only; proofs via K4D9P.classOK_of_classOKF) — rows a ∈ [9] of cls_15_10 (K4D9P.classOK_of_rows). -/

@[expose] public section
namespace K4D9P.L43.Cls
open K4D9C K4D9P

universe u

theorem row_15_10_9 : rowOK [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] 28 R_15_10 9 = true := by decide +kernel

end K4D9P.L43.Cls
end
