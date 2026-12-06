module

public import K4D9P.BoxF
public import K4D9P.L43.Cls23bR0

/-! (4,3) class certificates at Δ = 9, block 23, part b (split of Cls23 for the 1000 MiB cap; packaging only; proofs via K4D9P.classOK_of_classOKF) — rows a ∈ [8] of cls_16_9 (K4D9P.classOK_of_rows). -/

@[expose] public section
namespace K4D9P.L43.Cls
open K4D9C K4D9P

universe u

theorem row_16_9_8 : rowOK [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3)] 26 R_16_9 8 = true := by decide +kernel

end K4D9P.L43.Cls
end
