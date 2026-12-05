module

public import K4D9B.Step10.C
import K4D9B.D10.G0
import K4D9B.D10.G1

/-! K4D9B.Step10.P0 — `step10` for parents 0 ≤ k < 25 (split by b3d9/stepsplit/splitstep.py; native, Neon review pending). -/

@[expose] public section
namespace K4D9B.St
open K4D9B

theorem step10_p0 (k : Nat) (h0 : 0 ≤ k) (hk : k < 25) (hv : k ∉ cut10) :
    ∀ Nb ∈ subs 10, 25 ≤ ecnt 10 (bank10.getD k 0) + Nb.length → AttGood 10 (bank10.getD k 0) Nb bank11 := by
  interval_cases k
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G0.g4
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G0.g11
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G1.g16
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv

end K4D9B.St
end
