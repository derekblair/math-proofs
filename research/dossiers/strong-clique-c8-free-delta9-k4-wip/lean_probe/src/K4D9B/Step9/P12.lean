module

public import K4D9B.Step9.C
import K4D9B.D9.G72
import K4D9B.D9.G73
import K4D9B.D9.G74
import K4D9B.D9.G75
import K4D9B.D9.G76
import K4D9B.D9.G77

/-! K4D9B.Step9.P12 — `step9` for parents 300 ≤ k < 325 (split by b3d9/stepsplit/splitstep.py; native, Neon review pending). -/

@[expose] public section
namespace K4D9B.St
open K4D9B

theorem step9_p12 (k : Nat) (h0 : 300 ≤ k) (hk : k < 325) (hv : k ∉ cut9) :
    ∀ Nb ∈ subs 9, 22 ≤ ecnt 9 (bank9.getD k 0) + Nb.length → AttGood 9 (bank9.getD k 0) Nb bank10 := by
  interval_cases k
  · exact K4D9B.D9.G72.g300
  · exact absurd (by decide) hv
  · exact K4D9B.D9.G72.g302
  · exact K4D9B.D9.G73.g303
  · exact K4D9B.D9.G73.g304
  · exact K4D9B.D9.G73.g305
  · exact K4D9B.D9.G73.g306
  · exact absurd (by decide) hv
  · exact K4D9B.D9.G74.g308
  · exact K4D9B.D9.G74.g309
  · exact K4D9B.D9.G74.g310
  · exact K4D9B.D9.G74.g311
  · exact K4D9B.D9.G75.g312
  · exact K4D9B.D9.G75.g313
  · exact K4D9B.D9.G75.g314
  · exact K4D9B.D9.G75.g315
  · exact K4D9B.D9.G76.g316
  · exact K4D9B.D9.G76.g317
  · exact K4D9B.D9.G76.g318
  · exact K4D9B.D9.G76.g319
  · exact absurd (by decide) hv
  · exact K4D9B.D9.G77.g321
  · exact K4D9B.D9.G77.g322
  · exact K4D9B.D9.G77.g323
  · exact K4D9B.D9.G77.g324

end K4D9B.St
end
