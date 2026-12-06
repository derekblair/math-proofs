module

public import K4D9B.Step10.C
import K4D9B.D10.G45
import K4D9B.D10.G46
import K4D9B.D10.G47
import K4D9B.D10.G48
import K4D9B.D10.G49
import K4D9B.D10.G50
import K4D9B.D10.G51
import K4D9B.D10.G52
import K4D9B.D10.G53
import K4D9B.D10.G54

/-! K4D9B.Step10.P10 — `step10` for parents 250 ≤ k < 275 (split by b3d9/stepsplit/splitstep.py; native, Neon review pending). -/

@[expose] public section
namespace K4D9B.St
open K4D9B

theorem step10_p10 (k : Nat) (h0 : 250 ≤ k) (hk : k < 275) (hv : k ∉ cut10) :
    ∀ Nb ∈ subs 10, 25 ≤ ecnt 10 (bank10.getD k 0) + Nb.length → AttGood 10 (bank10.getD k 0) Nb bank11 := by
  interval_cases k
  · exact K4D9B.D10.G45.g250
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G46.g254
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G46.g258
  · exact K4D9B.D10.G47.g259
  · exact K4D9B.D10.G47.g260
  · exact K4D9B.D10.G48.g261
  · exact absurd (by decide) hv
  · exact K4D9B.D10.G48.g263
  · exact K4D9B.D10.G49.g264
  · exact K4D9B.D10.G49.g265
  · exact K4D9B.D10.G50.g266
  · exact K4D9B.D10.G50.g267
  · exact K4D9B.D10.G51.g268
  · exact K4D9B.D10.G51.g269
  · exact K4D9B.D10.G52.g270
  · exact K4D9B.D10.G52.g271
  · exact K4D9B.D10.G53.g272
  · exact K4D9B.D10.G53.g273
  · exact K4D9B.D10.G54.g274

end K4D9B.St
end
