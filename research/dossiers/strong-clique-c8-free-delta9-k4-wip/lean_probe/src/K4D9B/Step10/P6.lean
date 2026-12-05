module

public import K4D9B.Step10.C
import K4D9B.D10.G15
import K4D9B.D10.G16
import K4D9B.D10.G17
import K4D9B.D10.G18
import K4D9B.D10.G19
import K4D9B.D10.G20

/-! K4D9B.Step10.P6 — `step10` for parents 150 ≤ k < 175 (split by b3d9/stepsplit/splitstep.py; native, Neon review pending). -/

@[expose] public section
namespace K4D9B.St
open K4D9B

theorem step10_p6 (k : Nat) (h0 : 150 ≤ k) (hk : k < 175) (hv : k ∉ cut10) :
    ∀ Nb ∈ subs 10, 25 ≤ ecnt 10 (bank10.getD k 0) + Nb.length → AttGood 10 (bank10.getD k 0) Nb bank11 := by
  interval_cases k
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G15.g153
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G16.g156
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G16.g161
  · exact K4D9B.D10.G17.g162
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G17.g164
  · exact K4D9B.D10.G18.g165
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G18.g167
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G19.g171
  · exact K4D9B.D10.G19.g172
  · exact K4D9B.D10.G20.g173
  · exact absurd (by decide) hv

end K4D9B.St
end
