module

public import K4D9B.Step9.C
import K4D9B.D9.G12
import K4D9B.D9.G13
import K4D9B.D9.G14
import K4D9B.D9.G15
import K4D9B.D9.G16
import K4D9B.D9.G17
import K4D9B.D9.G18

/-! K4D9B.Step9.P2 — `step9` for parents 50 ≤ k < 75 (split by b3d9/stepsplit/splitstep.py; native, Neon review pending). -/

@[expose] public section
namespace K4D9B.St
open K4D9B

theorem step9_p2 (k : Nat) (h0 : 50 ≤ k) (hk : k < 75) (hv : k ∉ cut9) :
    ∀ Nb ∈ subs 9, 22 ≤ ecnt 9 (bank9.getD k 0) + Nb.length → AttGood 9 (bank9.getD k 0) Nb bank10 := by
  interval_cases k
  · exact K4D9B.D9.G12.g50
  · exact K4D9B.D9.G12.g51
  · exact K4D9B.D9.G12.g52
  · exact K4D9B.D9.G12.g53
  · exact K4D9B.D9.G13.g54
  · exact K4D9B.D9.G13.g55
  · exact K4D9B.D9.G13.g56
  · exact K4D9B.D9.G13.g57
  · exact K4D9B.D9.G14.g58
  · exact K4D9B.D9.G14.g59
  · exact K4D9B.D9.G14.g60
  · exact K4D9B.D9.G14.g61
  · exact K4D9B.D9.G15.g62
  · exact K4D9B.D9.G15.g63
  · exact K4D9B.D9.G15.g64
  · exact K4D9B.D9.G15.g65
  · exact K4D9B.D9.G16.g66
  · exact K4D9B.D9.G16.g67
  · exact K4D9B.D9.G16.g68
  · exact K4D9B.D9.G16.g69
  · exact K4D9B.D9.G17.g70
  · exact K4D9B.D9.G17.g71
  · exact K4D9B.D9.G17.g72
  · exact K4D9B.D9.G17.g73
  · exact K4D9B.D9.G18.g74

end K4D9B.St
end
