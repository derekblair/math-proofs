module

public import K4D9B.Step9.C
import K4D9B.D9.G78
import K4D9B.D9.G79
import K4D9B.D9.G80
import K4D9B.D9.G81
import K4D9B.D9.G82
import K4D9B.D9.G83
import K4D9B.D9.G84

/-! K4D9B.Step9.P13 — `step9` for parents 325 ≤ k < 350 (split by b3d9/stepsplit/splitstep.py; native, Neon review pending). -/

@[expose] public section
namespace K4D9B.St
open K4D9B

theorem step9_p13 (k : Nat) (h0 : 325 ≤ k) (hk : k < 350) (hv : k ∉ cut9) :
    ∀ Nb ∈ subs 9, 22 ≤ ecnt 9 (bank9.getD k 0) + Nb.length → AttGood 9 (bank9.getD k 0) Nb bank10 := by
  interval_cases k
  · exact K4D9B.D9.G78.g325
  · exact K4D9B.D9.G78.g326
  · exact K4D9B.D9.G78.g327
  · exact K4D9B.D9.G78.g328
  · exact K4D9B.D9.G79.g329
  · exact K4D9B.D9.G79.g330
  · exact K4D9B.D9.G79.g331
  · exact K4D9B.D9.G79.g332
  · exact K4D9B.D9.G80.g333
  · exact K4D9B.D9.G80.g334
  · exact K4D9B.D9.G80.g335
  · exact K4D9B.D9.G80.g336
  · exact K4D9B.D9.G81.g337
  · exact K4D9B.D9.G81.g338
  · exact K4D9B.D9.G81.g339
  · exact K4D9B.D9.G81.g340
  · exact K4D9B.D9.G82.g341
  · exact K4D9B.D9.G82.g342
  · exact K4D9B.D9.G82.g343
  · exact K4D9B.D9.G82.g344
  · exact K4D9B.D9.G83.g345
  · exact K4D9B.D9.G83.g346
  · exact K4D9B.D9.G83.g347
  · exact K4D9B.D9.G83.g348
  · exact K4D9B.D9.G84.g349

end K4D9B.St
end
