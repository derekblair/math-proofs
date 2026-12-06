module

public import K4D9B.Step9.C
import K4D9B.D9.G60
import K4D9B.D9.G61
import K4D9B.D9.G62
import K4D9B.D9.G63
import K4D9B.D9.G64
import K4D9B.D9.G65
import K4D9B.D9.G66

/-! K4D9B.Step9.P10 — `step9` for parents 250 ≤ k < 275 (split by b3d9/stepsplit/splitstep.py; native, Neon review pending). -/

@[expose] public section
namespace K4D9B.St
open K4D9B

theorem step9_p10 (k : Nat) (h0 : 250 ≤ k) (hk : k < 275) (hv : k ∉ cut9) :
    ∀ Nb ∈ subs 9, 22 ≤ ecnt 9 (bank9.getD k 0) + Nb.length → AttGood 9 (bank9.getD k 0) Nb bank10 := by
  interval_cases k
  · exact K4D9B.D9.G60.g250
  · exact K4D9B.D9.G60.g251
  · exact K4D9B.D9.G60.g252
  · exact K4D9B.D9.G61.g253
  · exact K4D9B.D9.G61.g254
  · exact K4D9B.D9.G61.g255
  · exact K4D9B.D9.G61.g256
  · exact K4D9B.D9.G62.g257
  · exact K4D9B.D9.G62.g258
  · exact K4D9B.D9.G62.g259
  · exact K4D9B.D9.G62.g260
  · exact K4D9B.D9.G63.g261
  · exact K4D9B.D9.G63.g262
  · exact K4D9B.D9.G63.g263
  · exact K4D9B.D9.G63.g264
  · exact K4D9B.D9.G64.g265
  · exact K4D9B.D9.G64.g266
  · exact K4D9B.D9.G64.g267
  · exact K4D9B.D9.G64.g268
  · exact K4D9B.D9.G65.g269
  · exact K4D9B.D9.G65.g270
  · exact K4D9B.D9.G65.g271
  · exact K4D9B.D9.G65.g272
  · exact K4D9B.D9.G66.g273
  · exact K4D9B.D9.G66.g274

end K4D9B.St
end
