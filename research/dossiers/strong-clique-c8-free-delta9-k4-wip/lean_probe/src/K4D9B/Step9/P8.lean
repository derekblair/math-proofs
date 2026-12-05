module

public import K4D9B.Step9.C
import K4D9B.D9.G47
import K4D9B.D9.G48
import K4D9B.D9.G49
import K4D9B.D9.G50
import K4D9B.D9.G51
import K4D9B.D9.G52
import K4D9B.D9.G53

/-! K4D9B.Step9.P8 — `step9` for parents 200 ≤ k < 225 (split by b3d9/stepsplit/splitstep.py; native, Neon review pending). -/

@[expose] public section
namespace K4D9B.St
open K4D9B

theorem step9_p8 (k : Nat) (h0 : 200 ≤ k) (hk : k < 225) (hv : k ∉ cut9) :
    ∀ Nb ∈ subs 9, 22 ≤ ecnt 9 (bank9.getD k 0) + Nb.length → AttGood 9 (bank9.getD k 0) Nb bank10 := by
  interval_cases k
  · exact K4D9B.D9.G47.g200
  · exact K4D9B.D9.G48.g201
  · exact K4D9B.D9.G48.g202
  · exact K4D9B.D9.G48.g203
  · exact K4D9B.D9.G48.g204
  · exact K4D9B.D9.G49.g205
  · exact K4D9B.D9.G49.g206
  · exact K4D9B.D9.G49.g207
  · exact K4D9B.D9.G49.g208
  · exact K4D9B.D9.G50.g209
  · exact K4D9B.D9.G50.g210
  · exact K4D9B.D9.G50.g211
  · exact K4D9B.D9.G50.g212
  · exact K4D9B.D9.G51.g213
  · exact K4D9B.D9.G51.g214
  · exact K4D9B.D9.G51.g215
  · exact K4D9B.D9.G51.g216
  · exact K4D9B.D9.G52.g217
  · exact K4D9B.D9.G52.g218
  · exact K4D9B.D9.G52.g219
  · exact K4D9B.D9.G52.g220
  · exact K4D9B.D9.G53.g221
  · exact K4D9B.D9.G53.g222
  · exact K4D9B.D9.G53.g223
  · exact K4D9B.D9.G53.g224

end K4D9B.St
end
