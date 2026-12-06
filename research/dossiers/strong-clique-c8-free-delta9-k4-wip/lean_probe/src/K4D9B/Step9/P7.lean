module

public import K4D9B.Step9.C
import K4D9B.D9.G41
import K4D9B.D9.G42
import K4D9B.D9.G43
import K4D9B.D9.G44
import K4D9B.D9.G45
import K4D9B.D9.G46
import K4D9B.D9.G47

/-! K4D9B.Step9.P7 — `step9` for parents 175 ≤ k < 200 (split by b3d9/stepsplit/splitstep.py; native, Neon review pending). -/

@[expose] public section
namespace K4D9B.St
open K4D9B

theorem step9_p7 (k : Nat) (h0 : 175 ≤ k) (hk : k < 200) (hv : k ∉ cut9) :
    ∀ Nb ∈ subs 9, 22 ≤ ecnt 9 (bank9.getD k 0) + Nb.length → AttGood 9 (bank9.getD k 0) Nb bank10 := by
  interval_cases k
  · exact K4D9B.D9.G41.g175
  · exact absurd (by decide) hv
  · exact K4D9B.D9.G42.g177
  · exact K4D9B.D9.G42.g178
  · exact K4D9B.D9.G42.g179
  · exact K4D9B.D9.G42.g180
  · exact K4D9B.D9.G43.g181
  · exact K4D9B.D9.G43.g182
  · exact K4D9B.D9.G43.g183
  · exact K4D9B.D9.G43.g184
  · exact K4D9B.D9.G44.g185
  · exact K4D9B.D9.G44.g186
  · exact K4D9B.D9.G44.g187
  · exact K4D9B.D9.G44.g188
  · exact K4D9B.D9.G45.g189
  · exact K4D9B.D9.G45.g190
  · exact K4D9B.D9.G45.g191
  · exact K4D9B.D9.G45.g192
  · exact K4D9B.D9.G46.g193
  · exact K4D9B.D9.G46.g194
  · exact K4D9B.D9.G46.g195
  · exact K4D9B.D9.G46.g196
  · exact K4D9B.D9.G47.g197
  · exact K4D9B.D9.G47.g198
  · exact K4D9B.D9.G47.g199

end K4D9B.St
end
