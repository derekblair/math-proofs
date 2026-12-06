module

public import K4D9B.Step10.C
import K4D9B.D10.G20
import K4D9B.D10.G21
import K4D9B.D10.G22
import K4D9B.D10.G23
import K4D9B.D10.G24
import K4D9B.D10.G25
import K4D9B.D10.G26
import K4D9B.D10.G27
import K4D9B.D10.G28
import K4D9B.D10.G29
import K4D9B.D10.G30
import K4D9B.D10.G31
import K4D9B.D10.G32

/-! K4D9B.Step10.P7 — `step10` for parents 175 ≤ k < 200 (split by b3d9/stepsplit/splitstep.py; native, Neon review pending). -/

@[expose] public section
namespace K4D9B.St
open K4D9B

theorem step10_p7 (k : Nat) (h0 : 175 ≤ k) (hk : k < 200) (hv : k ∉ cut10) :
    ∀ Nb ∈ subs 10, 25 ≤ ecnt 10 (bank10.getD k 0) + Nb.length → AttGood 10 (bank10.getD k 0) Nb bank11 := by
  interval_cases k
  · exact K4D9B.D10.G20.g175
  · exact K4D9B.D10.G21.g176
  · exact K4D9B.D10.G21.g177
  · exact K4D9B.D10.G22.g178
  · exact K4D9B.D10.G22.g179
  · exact K4D9B.D10.G23.g180
  · exact K4D9B.D10.G23.g181
  · exact K4D9B.D10.G24.g182
  · exact K4D9B.D10.G24.g183
  · exact K4D9B.D10.G25.g184
  · exact K4D9B.D10.G25.g185
  · exact K4D9B.D10.G26.g186
  · exact K4D9B.D10.G26.g187
  · exact K4D9B.D10.G27.g188
  · exact K4D9B.D10.G27.g189
  · exact K4D9B.D10.G28.g190
  · exact K4D9B.D10.G28.g191
  · exact K4D9B.D10.G29.g192
  · exact K4D9B.D10.G29.g193
  · exact K4D9B.D10.G30.g194
  · exact K4D9B.D10.G30.g195
  · exact K4D9B.D10.G31.g196
  · exact K4D9B.D10.G31.g197
  · exact K4D9B.D10.G32.g198
  · exact K4D9B.D10.G32.g199

end K4D9B.St
end
