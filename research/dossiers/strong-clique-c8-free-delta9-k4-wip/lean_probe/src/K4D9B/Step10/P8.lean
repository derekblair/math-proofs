module

public import K4D9B.Step10.C
import K4D9B.D10.G33
import K4D9B.D10.G34
import K4D9B.D10.G35
import K4D9B.D10.G36
import K4D9B.D10.G37
import K4D9B.D10.G38
import K4D9B.D10.G39

/-! K4D9B.Step10.P8 — `step10` for parents 200 ≤ k < 225 (split by b3d9/stepsplit/splitstep.py; native, Neon review pending). -/

@[expose] public section
namespace K4D9B.St
open K4D9B

theorem step10_p8 (k : Nat) (h0 : 200 ≤ k) (hk : k < 225) (hv : k ∉ cut10) :
    ∀ Nb ∈ subs 10, 25 ≤ ecnt 10 (bank10.getD k 0) + Nb.length → AttGood 10 (bank10.getD k 0) Nb bank11 := by
  interval_cases k
  · exact K4D9B.D10.G33.g200
  · exact K4D9B.D10.G33.g201
  · exact K4D9B.D10.G34.g202
  · exact K4D9B.D10.G34.g203
  · exact K4D9B.D10.G35.g204
  · exact K4D9B.D10.G35.g205
  · exact K4D9B.D10.G36.g206
  · exact K4D9B.D10.G36.g207
  · exact K4D9B.D10.G37.g208
  · exact K4D9B.D10.G37.g209
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G38.g215
  · exact K4D9B.D10.G38.g216
  · exact K4D9B.D10.G39.g217
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G39.g222
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv

end K4D9B.St
end
