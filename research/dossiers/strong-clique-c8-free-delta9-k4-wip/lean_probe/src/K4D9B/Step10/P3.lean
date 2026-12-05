module

public import K4D9B.Step10.C
import K4D9B.D10.G6
import K4D9B.D10.G7
import K4D9B.D10.G8

/-! K4D9B.Step10.P3 — `step10` for parents 75 ≤ k < 100 (split by b3d9/stepsplit/splitstep.py; native, Neon review pending). -/

@[expose] public section
namespace K4D9B.St
open K4D9B

theorem step10_p3 (k : Nat) (h0 : 75 ≤ k) (hk : k < 100) (hv : k ∉ cut10) :
    ∀ Nb ∈ subs 10, 25 ≤ ecnt 10 (bank10.getD k 0) + Nb.length → AttGood 10 (bank10.getD k 0) Nb bank11 := by
  interval_cases k
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G6.g79
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G6.g81
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G7.g83
  · exact K4D9B.D10.G7.g84
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G8.g89
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G8.g97
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv

end K4D9B.St
end
