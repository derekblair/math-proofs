module

public import K4D9B.Step9.C
import K4D9B.D9.G54
import K4D9B.D9.G55
import K4D9B.D9.G56
import K4D9B.D9.G57
import K4D9B.D9.G58
import K4D9B.D9.G59
import K4D9B.D9.G60

/-! K4D9B.Step9.P9 — `step9` for parents 225 ≤ k < 250 (split by b3d9/stepsplit/splitstep.py; native, Neon review pending). -/

@[expose] public section
namespace K4D9B.St
open K4D9B

theorem step9_p9 (k : Nat) (h0 : 225 ≤ k) (hk : k < 250) (hv : k ∉ cut9) :
    ∀ Nb ∈ subs 9, 22 ≤ ecnt 9 (bank9.getD k 0) + Nb.length → AttGood 9 (bank9.getD k 0) Nb bank10 := by
  interval_cases k
  · exact K4D9B.D9.G54.g225
  · exact K4D9B.D9.G54.g226
  · exact K4D9B.D9.G54.g227
  · exact K4D9B.D9.G54.g228
  · exact K4D9B.D9.G55.g229
  · exact K4D9B.D9.G55.g230
  · exact K4D9B.D9.G55.g231
  · exact K4D9B.D9.G55.g232
  · exact K4D9B.D9.G56.g233
  · exact K4D9B.D9.G56.g234
  · exact K4D9B.D9.G56.g235
  · exact K4D9B.D9.G56.g236
  · exact K4D9B.D9.G57.g237
  · exact K4D9B.D9.G57.g238
  · exact K4D9B.D9.G57.g239
  · exact K4D9B.D9.G57.g240
  · exact K4D9B.D9.G58.g241
  · exact K4D9B.D9.G58.g242
  · exact K4D9B.D9.G58.g243
  · exact K4D9B.D9.G58.g244
  · exact K4D9B.D9.G59.g245
  · exact K4D9B.D9.G59.g246
  · exact K4D9B.D9.G59.g247
  · exact K4D9B.D9.G59.g248
  · exact K4D9B.D9.G60.g249

end K4D9B.St
end
