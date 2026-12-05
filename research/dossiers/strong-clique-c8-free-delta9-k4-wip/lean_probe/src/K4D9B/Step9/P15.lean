module

public import K4D9B.Step9.C
import K4D9B.D9.G90
import K4D9B.D9.G91
import K4D9B.D9.G92
import K4D9B.D9.G93
import K4D9B.D9.G94
import K4D9B.D9.G95

/-! K4D9B.Step9.P15 — `step9` for parents 375 ≤ k < 397 (split by b3d9/stepsplit/splitstep.py; native, Neon review pending). -/

@[expose] public section
namespace K4D9B.St
open K4D9B

theorem step9_p15 (k : Nat) (h0 : 375 ≤ k) (hk : k < 397) (hv : k ∉ cut9) :
    ∀ Nb ∈ subs 9, 22 ≤ ecnt 9 (bank9.getD k 0) + Nb.length → AttGood 9 (bank9.getD k 0) Nb bank10 := by
  interval_cases k
  · exact K4D9B.D9.G90.g375
  · exact K4D9B.D9.G90.g376
  · exact K4D9B.D9.G91.g377
  · exact K4D9B.D9.G91.g378
  · exact K4D9B.D9.G91.g379
  · exact K4D9B.D9.G91.g380
  · exact K4D9B.D9.G92.g381
  · exact K4D9B.D9.G92.g382
  · exact K4D9B.D9.G92.g383
  · exact K4D9B.D9.G92.g384
  · exact K4D9B.D9.G93.g385
  · exact K4D9B.D9.G93.g386
  · exact K4D9B.D9.G93.g387
  · exact K4D9B.D9.G93.g388
  · exact K4D9B.D9.G94.g389
  · exact K4D9B.D9.G94.g390
  · exact K4D9B.D9.G94.g391
  · exact K4D9B.D9.G94.g392
  · exact K4D9B.D9.G95.g393
  · exact K4D9B.D9.G95.g394
  · exact K4D9B.D9.G95.g395
  · exact K4D9B.D9.G95.g396

end K4D9B.St
end
