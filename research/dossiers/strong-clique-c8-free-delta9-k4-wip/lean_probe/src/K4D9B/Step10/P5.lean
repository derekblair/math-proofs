module

public import K4D9B.Step10.C
import K4D9B.D10.G11
import K4D9B.D10.G12
import K4D9B.D10.G13
import K4D9B.D10.G14
import K4D9B.D10.G15

/-! K4D9B.Step10.P5 — `step10` for parents 125 ≤ k < 150 (split by b3d9/stepsplit/splitstep.py; native, Neon review pending). -/

@[expose] public section
namespace K4D9B.St
open K4D9B

theorem step10_p5 (k : Nat) (h0 : 125 ≤ k) (hk : k < 150) (hv : k ∉ cut10) :
    ∀ Nb ∈ subs 10, 25 ≤ ecnt 10 (bank10.getD k 0) + Nb.length → AttGood 10 (bank10.getD k 0) Nb bank11 := by
  interval_cases k
  · exact K4D9B.D10.G11.g125
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G11.g127
  · exact K4D9B.D10.G12.g128
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G12.g130
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G13.g134
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G13.g137
  · exact K4D9B.D10.G14.g138
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G14.g142
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G15.g145
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv

end K4D9B.St
end
