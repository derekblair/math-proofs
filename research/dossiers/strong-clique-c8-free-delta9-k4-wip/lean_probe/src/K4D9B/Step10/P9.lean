module

public import K4D9B.Step10.C
import K4D9B.D10.G40
import K4D9B.D10.G41
import K4D9B.D10.G42
import K4D9B.D10.G43
import K4D9B.D10.G44
import K4D9B.D10.G45

/-! K4D9B.Step10.P9 — `step10` for parents 225 ≤ k < 250 (split by b3d9/stepsplit/splitstep.py; native, Neon review pending). -/

@[expose] public section
namespace K4D9B.St
open K4D9B

theorem step10_p9 (k : Nat) (h0 : 225 ≤ k) (hk : k < 250) (hv : k ∉ cut10) :
    ∀ Nb ∈ subs 10, 25 ≤ ecnt 10 (bank10.getD k 0) + Nb.length → AttGood 10 (bank10.getD k 0) Nb bank11 := by
  interval_cases k
  · exact K4D9B.D10.G40.g225
  · exact K4D9B.D10.G40.g226
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G41.g230
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G41.g234
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G42.g236
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G42.g239
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G43.g244
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G43.g246
  · exact K4D9B.D10.G44.g247
  · exact K4D9B.D10.G44.g248
  · exact K4D9B.D10.G45.g249

end K4D9B.St
end
