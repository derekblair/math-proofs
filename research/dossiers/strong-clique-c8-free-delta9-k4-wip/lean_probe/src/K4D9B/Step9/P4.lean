module

public import K4D9B.Step9.C
import K4D9B.D9.G24
import K4D9B.D9.G25
import K4D9B.D9.G26
import K4D9B.D9.G27
import K4D9B.D9.G28
import K4D9B.D9.G29
import K4D9B.D9.G30

/-! K4D9B.Step9.P4 — `step9` for parents 100 ≤ k < 125 (split by b3d9/stepsplit/splitstep.py; native, Neon review pending). -/

@[expose] public section
namespace K4D9B.St
open K4D9B

theorem step9_p4 (k : Nat) (h0 : 100 ≤ k) (hk : k < 125) (hv : k ∉ cut9) :
    ∀ Nb ∈ subs 9, 22 ≤ ecnt 9 (bank9.getD k 0) + Nb.length → AttGood 9 (bank9.getD k 0) Nb bank10 := by
  interval_cases k
  · exact K4D9B.D9.G24.g100
  · exact K4D9B.D9.G24.g101
  · exact K4D9B.D9.G24.g102
  · exact K4D9B.D9.G25.g103
  · exact K4D9B.D9.G25.g104
  · exact K4D9B.D9.G25.g105
  · exact K4D9B.D9.G25.g106
  · exact K4D9B.D9.G26.g107
  · exact K4D9B.D9.G26.g108
  · exact K4D9B.D9.G26.g109
  · exact K4D9B.D9.G26.g110
  · exact K4D9B.D9.G27.g111
  · exact K4D9B.D9.G27.g112
  · exact K4D9B.D9.G27.g113
  · exact K4D9B.D9.G27.g114
  · exact K4D9B.D9.G28.g115
  · exact K4D9B.D9.G28.g116
  · exact K4D9B.D9.G28.g117
  · exact K4D9B.D9.G28.g118
  · exact K4D9B.D9.G29.g119
  · exact K4D9B.D9.G29.g120
  · exact K4D9B.D9.G29.g121
  · exact K4D9B.D9.G29.g122
  · exact K4D9B.D9.G30.g123
  · exact K4D9B.D9.G30.g124

end K4D9B.St
end
