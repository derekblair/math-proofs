module

public import K4D9B.Step9.C
import K4D9B.D9.G84
import K4D9B.D9.G85
import K4D9B.D9.G86
import K4D9B.D9.G87
import K4D9B.D9.G88
import K4D9B.D9.G89
import K4D9B.D9.G90

/-! K4D9B.Step9.P14 — `step9` for parents 350 ≤ k < 375 (split by b3d9/stepsplit/splitstep.py; native, Neon review pending). -/

@[expose] public section
namespace K4D9B.St
open K4D9B

theorem step9_p14 (k : Nat) (h0 : 350 ≤ k) (hk : k < 375) (hv : k ∉ cut9) :
    ∀ Nb ∈ subs 9, 22 ≤ ecnt 9 (bank9.getD k 0) + Nb.length → AttGood 9 (bank9.getD k 0) Nb bank10 := by
  interval_cases k
  · exact K4D9B.D9.G84.g350
  · exact K4D9B.D9.G84.g351
  · exact K4D9B.D9.G84.g352
  · exact K4D9B.D9.G85.g353
  · exact K4D9B.D9.G85.g354
  · exact K4D9B.D9.G85.g355
  · exact K4D9B.D9.G85.g356
  · exact K4D9B.D9.G86.g357
  · exact K4D9B.D9.G86.g358
  · exact K4D9B.D9.G86.g359
  · exact K4D9B.D9.G86.g360
  · exact K4D9B.D9.G87.g361
  · exact K4D9B.D9.G87.g362
  · exact K4D9B.D9.G87.g363
  · exact K4D9B.D9.G87.g364
  · exact K4D9B.D9.G88.g365
  · exact K4D9B.D9.G88.g366
  · exact K4D9B.D9.G88.g367
  · exact K4D9B.D9.G88.g368
  · exact K4D9B.D9.G89.g369
  · exact K4D9B.D9.G89.g370
  · exact K4D9B.D9.G89.g371
  · exact K4D9B.D9.G89.g372
  · exact K4D9B.D9.G90.g373
  · exact K4D9B.D9.G90.g374

end K4D9B.St
end
