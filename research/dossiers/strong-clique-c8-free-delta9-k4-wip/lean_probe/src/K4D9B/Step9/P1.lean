module

public import K4D9B.Step9.C
import K4D9B.D9.G6
import K4D9B.D9.G7
import K4D9B.D9.G8
import K4D9B.D9.G9
import K4D9B.D9.G10
import K4D9B.D9.G11

/-! K4D9B.Step9.P1 — `step9` for parents 25 ≤ k < 50 (split by b3d9/stepsplit/splitstep.py; native, Neon review pending). -/

@[expose] public section
namespace K4D9B.St
open K4D9B

theorem step9_p1 (k : Nat) (h0 : 25 ≤ k) (hk : k < 50) (hv : k ∉ cut9) :
    ∀ Nb ∈ subs 9, 22 ≤ ecnt 9 (bank9.getD k 0) + Nb.length → AttGood 9 (bank9.getD k 0) Nb bank10 := by
  interval_cases k
  · exact K4D9B.D9.G6.g25
  · exact absurd (by decide) hv
  · exact K4D9B.D9.G6.g27
  · exact K4D9B.D9.G6.g28
  · exact K4D9B.D9.G6.g29
  · exact K4D9B.D9.G7.g30
  · exact K4D9B.D9.G7.g31
  · exact K4D9B.D9.G7.g32
  · exact K4D9B.D9.G7.g33
  · exact K4D9B.D9.G8.g34
  · exact K4D9B.D9.G8.g35
  · exact K4D9B.D9.G8.g36
  · exact K4D9B.D9.G8.g37
  · exact K4D9B.D9.G9.g38
  · exact K4D9B.D9.G9.g39
  · exact K4D9B.D9.G9.g40
  · exact K4D9B.D9.G9.g41
  · exact K4D9B.D9.G10.g42
  · exact K4D9B.D9.G10.g43
  · exact K4D9B.D9.G10.g44
  · exact K4D9B.D9.G10.g45
  · exact K4D9B.D9.G11.g46
  · exact K4D9B.D9.G11.g47
  · exact K4D9B.D9.G11.g48
  · exact K4D9B.D9.G11.g49

end K4D9B.St
end
