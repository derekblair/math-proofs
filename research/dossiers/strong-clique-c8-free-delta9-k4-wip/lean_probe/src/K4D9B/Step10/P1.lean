module

public import K4D9B.Step10.C
import K4D9B.D10.G1
import K4D9B.D10.G2
import K4D9B.D10.G3
import K4D9B.D10.G4

/-! K4D9B.Step10.P1 — `step10` for parents 25 ≤ k < 50 (split by b3d9/stepsplit/splitstep.py; native, Neon review pending). -/

@[expose] public section
namespace K4D9B.St
open K4D9B

theorem step10_p1 (k : Nat) (h0 : 25 ≤ k) (hk : k < 50) (hv : k ∉ cut10) :
    ∀ Nb ∈ subs 10, 25 ≤ ecnt 10 (bank10.getD k 0) + Nb.length → AttGood 10 (bank10.getD k 0) Nb bank11 := by
  interval_cases k
  · exact K4D9B.D10.G1.g25
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G2.g28
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G2.g31
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G3.g33
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G3.g37
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G4.g42
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G4.g45
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv

end K4D9B.St
end
