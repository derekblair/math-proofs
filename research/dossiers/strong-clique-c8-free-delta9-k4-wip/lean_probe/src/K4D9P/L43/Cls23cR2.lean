module

public import K4D9P.BoxF
public import K4D9P.L43.Cls23cR0

/-! (4,3) class certificates at Δ = 9, block 23, part c (split of Cls23 for the 1000 MiB cap; packaging only; proofs via K4D9P.classOK_of_classOKF) — rows a ∈ [6] of cls_16_10 (K4D9P.classOK_of_rows). -/

@[expose] public section
namespace K4D9P.L43.Cls
open K4D9C K4D9P

universe u

theorem row_16_10_6 : rowOK [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] 27 R_16_10 6 = true := by decide +kernel

end K4D9P.L43.Cls
end
