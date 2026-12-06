module

public import K4D9B.Step10.C
import K4D9B.D10.G67
import K4D9B.D10.G68
import K4D9B.D10.G69
import K4D9B.D10.G70

/-! K4D9B.Step10.P12 — `step10` for parents 300 ≤ k < 307 (split by b3d9/stepsplit/splitstep.py; native, Neon review pending). -/

@[expose] public section
namespace K4D9B.St
open K4D9B

theorem step10_p12 (k : Nat) (h0 : 300 ≤ k) (hk : k < 307) (hv : k ∉ cut10) :
    ∀ Nb ∈ subs 10, 25 ≤ ecnt 10 (bank10.getD k 0) + Nb.length → AttGood 10 (bank10.getD k 0) Nb bank11 := by
  interval_cases k
  · exact K4D9B.D10.G67.g300
  · exact K4D9B.D10.G67.g301
  · exact K4D9B.D10.G68.g302
  · exact K4D9B.D10.G68.g303
  · exact K4D9B.D10.G69.g304
  · exact K4D9B.D10.G69.g305
  · exact K4D9B.D10.G70.g306

end K4D9B.St
end
