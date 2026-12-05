module

public import K4D9B.Step9.C
import K4D9B.D9.G30
import K4D9B.D9.G31
import K4D9B.D9.G32
import K4D9B.D9.G33
import K4D9B.D9.G34
import K4D9B.D9.G35
import K4D9B.D9.G36

/-! K4D9B.Step9.P5 — `step9` for parents 125 ≤ k < 150 (split by b3d9/stepsplit/splitstep.py; native, Neon review pending). -/

@[expose] public section
namespace K4D9B.St
open K4D9B

theorem step9_p5 (k : Nat) (h0 : 125 ≤ k) (hk : k < 150) (hv : k ∉ cut9) :
    ∀ Nb ∈ subs 9, 22 ≤ ecnt 9 (bank9.getD k 0) + Nb.length → AttGood 9 (bank9.getD k 0) Nb bank10 := by
  interval_cases k
  · exact K4D9B.D9.G30.g125
  · exact K4D9B.D9.G30.g126
  · exact K4D9B.D9.G31.g127
  · exact K4D9B.D9.G31.g128
  · exact K4D9B.D9.G31.g129
  · exact K4D9B.D9.G31.g130
  · exact K4D9B.D9.G32.g131
  · exact K4D9B.D9.G32.g132
  · exact K4D9B.D9.G32.g133
  · exact K4D9B.D9.G32.g134
  · exact K4D9B.D9.G33.g135
  · exact K4D9B.D9.G33.g136
  · exact K4D9B.D9.G33.g137
  · exact K4D9B.D9.G33.g138
  · exact K4D9B.D9.G34.g139
  · exact K4D9B.D9.G34.g140
  · exact K4D9B.D9.G34.g141
  · exact K4D9B.D9.G34.g142
  · exact absurd (by decide) hv
  · exact K4D9B.D9.G35.g144
  · exact K4D9B.D9.G35.g145
  · exact K4D9B.D9.G35.g146
  · exact K4D9B.D9.G35.g147
  · exact K4D9B.D9.G36.g148
  · exact K4D9B.D9.G36.g149

end K4D9B.St
end
