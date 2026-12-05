module

public import K4D9B.Step10.C
import K4D9B.D10.G54
import K4D9B.D10.G55
import K4D9B.D10.G56
import K4D9B.D10.G57
import K4D9B.D10.G58
import K4D9B.D10.G59
import K4D9B.D10.G60
import K4D9B.D10.G61
import K4D9B.D10.G62
import K4D9B.D10.G63
import K4D9B.D10.G64
import K4D9B.D10.G65
import K4D9B.D10.G66

/-! K4D9B.Step10.P11 — `step10` for parents 275 ≤ k < 300 (split by b3d9/stepsplit/splitstep.py; native, Neon review pending). -/

@[expose] public section
namespace K4D9B.St
open K4D9B

theorem step10_p11 (k : Nat) (h0 : 275 ≤ k) (hk : k < 300) (hv : k ∉ cut10) :
    ∀ Nb ∈ subs 10, 25 ≤ ecnt 10 (bank10.getD k 0) + Nb.length → AttGood 10 (bank10.getD k 0) Nb bank11 := by
  interval_cases k
  · exact K4D9B.D10.G54.g275
  · exact K4D9B.D10.G55.g276
  · exact K4D9B.D10.G55.g277
  · exact K4D9B.D10.G56.g278
  · exact K4D9B.D10.G56.g279
  · exact K4D9B.D10.G57.g280
  · exact K4D9B.D10.G57.g281
  · exact K4D9B.D10.G58.g282
  · exact K4D9B.D10.G58.g283
  · exact K4D9B.D10.G59.g284
  · exact K4D9B.D10.G59.g285
  · exact K4D9B.D10.G60.g286
  · exact K4D9B.D10.G60.g287
  · exact K4D9B.D10.G61.g288
  · exact K4D9B.D10.G61.g289
  · exact K4D9B.D10.G62.g290
  · exact K4D9B.D10.G62.g291
  · exact K4D9B.D10.G63.g292
  · exact K4D9B.D10.G63.g293
  · exact K4D9B.D10.G64.g294
  · exact K4D9B.D10.G64.g295
  · exact K4D9B.D10.G65.g296
  · exact K4D9B.D10.G65.g297
  · exact K4D9B.D10.G66.g298
  · exact K4D9B.D10.G66.g299

end K4D9B.St
end
