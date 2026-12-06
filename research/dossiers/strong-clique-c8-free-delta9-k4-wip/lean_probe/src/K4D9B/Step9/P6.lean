module

public import K4D9B.Step9.C
import K4D9B.D9.G36
import K4D9B.D9.G37
import K4D9B.D9.G38
import K4D9B.D9.G39
import K4D9B.D9.G40
import K4D9B.D9.G41

/-! K4D9B.Step9.P6 — `step9` for parents 150 ≤ k < 175 (split by b3d9/stepsplit/splitstep.py; native, Neon review pending). -/

@[expose] public section
namespace K4D9B.St
open K4D9B

theorem step9_p6 (k : Nat) (h0 : 150 ≤ k) (hk : k < 175) (hv : k ∉ cut9) :
    ∀ Nb ∈ subs 9, 22 ≤ ecnt 9 (bank9.getD k 0) + Nb.length → AttGood 9 (bank9.getD k 0) Nb bank10 := by
  interval_cases k
  · exact K4D9B.D9.G36.g150
  · exact K4D9B.D9.G36.g151
  · exact K4D9B.D9.G37.g152
  · exact absurd (by decide) hv
  · exact K4D9B.D9.G37.g154
  · exact K4D9B.D9.G37.g155
  · exact K4D9B.D9.G37.g156
  · exact K4D9B.D9.G38.g157
  · exact absurd (by decide) hv
  · exact K4D9B.D9.G38.g159
  · exact K4D9B.D9.G38.g160
  · exact K4D9B.D9.G38.g161
  · exact K4D9B.D9.G39.g162
  · exact K4D9B.D9.G39.g163
  · exact K4D9B.D9.G39.g164
  · exact absurd (by decide) hv
  · exact K4D9B.D9.G39.g166
  · exact K4D9B.D9.G40.g167
  · exact K4D9B.D9.G40.g168
  · exact K4D9B.D9.G40.g169
  · exact K4D9B.D9.G40.g170
  · exact absurd (by decide) hv
  · exact K4D9B.D9.G41.g172
  · exact K4D9B.D9.G41.g173
  · exact K4D9B.D9.G41.g174

end K4D9B.St
end
