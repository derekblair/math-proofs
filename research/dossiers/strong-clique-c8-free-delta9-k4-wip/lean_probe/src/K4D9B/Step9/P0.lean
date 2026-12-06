module

public import K4D9B.Step9.C
import K4D9B.D9.G0
import K4D9B.D9.G1
import K4D9B.D9.G2
import K4D9B.D9.G3
import K4D9B.D9.G4
import K4D9B.D9.G5

/-! K4D9B.Step9.P0 — `step9` for parents 0 ≤ k < 25 (split by b3d9/stepsplit/splitstep.py; native, Neon review pending). -/

@[expose] public section
namespace K4D9B.St
open K4D9B

theorem step9_p0 (k : Nat) (h0 : 0 ≤ k) (hk : k < 25) (hv : k ∉ cut9) :
    ∀ Nb ∈ subs 9, 22 ≤ ecnt 9 (bank9.getD k 0) + Nb.length → AttGood 9 (bank9.getD k 0) Nb bank10 := by
  interval_cases k
  · exact K4D9B.D9.G0.g0
  · exact K4D9B.D9.G0.g1
  · exact K4D9B.D9.G0.g2
  · exact K4D9B.D9.G0.g3
  · exact K4D9B.D9.G1.g4
  · exact K4D9B.D9.G1.g5
  · exact K4D9B.D9.G1.g6
  · exact K4D9B.D9.G1.g7
  · exact K4D9B.D9.G2.g8
  · exact K4D9B.D9.G2.g9
  · exact absurd (by decide) hv
  · exact K4D9B.D9.G2.g11
  · exact K4D9B.D9.G2.g12
  · exact K4D9B.D9.G3.g13
  · exact K4D9B.D9.G3.g14
  · exact K4D9B.D9.G3.g15
  · exact K4D9B.D9.G3.g16
  · exact K4D9B.D9.G4.g17
  · exact K4D9B.D9.G4.g18
  · exact K4D9B.D9.G4.g19
  · exact K4D9B.D9.G4.g20
  · exact K4D9B.D9.G5.g21
  · exact K4D9B.D9.G5.g22
  · exact K4D9B.D9.G5.g23
  · exact K4D9B.D9.G5.g24

end K4D9B.St
end
