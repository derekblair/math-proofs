module

public import K4D9B.Step10.C
import K4D9B.D10.G9
import K4D9B.D10.G10

/-! K4D9B.Step10.P4 — `step10` for parents 100 ≤ k < 125 (split by b3d9/stepsplit/splitstep.py; native, Neon review pending). -/

@[expose] public section
namespace K4D9B.St
open K4D9B

theorem step10_p4 (k : Nat) (h0 : 100 ≤ k) (hk : k < 125) (hv : k ∉ cut10) :
    ∀ Nb ∈ subs 10, 25 ≤ ecnt 10 (bank10.getD k 0) + Nb.length → AttGood 10 (bank10.getD k 0) Nb bank11 := by
  interval_cases k
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G9.g101
  · exact K4D9B.D10.G9.g102
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G10.g107
  · exact K4D9B.D10.G10.g108
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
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
