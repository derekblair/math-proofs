module

public import K4D9B.Step9.C
import K4D9B.D9.G66
import K4D9B.D9.G67
import K4D9B.D9.G68
import K4D9B.D9.G69
import K4D9B.D9.G70
import K4D9B.D9.G71
import K4D9B.D9.G72

/-! K4D9B.Step9.P11 — `step9` for parents 275 ≤ k < 300 (split by b3d9/stepsplit/splitstep.py; native, Neon review pending). -/

@[expose] public section
namespace K4D9B.St
open K4D9B

theorem step9_p11 (k : Nat) (h0 : 275 ≤ k) (hk : k < 300) (hv : k ∉ cut9) :
    ∀ Nb ∈ subs 9, 22 ≤ ecnt 9 (bank9.getD k 0) + Nb.length → AttGood 9 (bank9.getD k 0) Nb bank10 := by
  interval_cases k
  · exact K4D9B.D9.G66.g275
  · exact K4D9B.D9.G66.g276
  · exact K4D9B.D9.G67.g277
  · exact K4D9B.D9.G67.g278
  · exact K4D9B.D9.G67.g279
  · exact K4D9B.D9.G67.g280
  · exact K4D9B.D9.G68.g281
  · exact K4D9B.D9.G68.g282
  · exact K4D9B.D9.G68.g283
  · exact K4D9B.D9.G68.g284
  · exact K4D9B.D9.G69.g285
  · exact K4D9B.D9.G69.g286
  · exact K4D9B.D9.G69.g287
  · exact K4D9B.D9.G69.g288
  · exact K4D9B.D9.G70.g289
  · exact K4D9B.D9.G70.g290
  · exact K4D9B.D9.G70.g291
  · exact K4D9B.D9.G70.g292
  · exact K4D9B.D9.G71.g293
  · exact K4D9B.D9.G71.g294
  · exact K4D9B.D9.G71.g295
  · exact K4D9B.D9.G71.g296
  · exact K4D9B.D9.G72.g297
  · exact K4D9B.D9.G72.g298
  · exact absurd (by decide) hv

end K4D9B.St
end
