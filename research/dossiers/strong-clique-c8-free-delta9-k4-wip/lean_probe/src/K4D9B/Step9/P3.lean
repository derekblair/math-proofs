module

public import K4D9B.Step9.C
import K4D9B.D9.G18
import K4D9B.D9.G19
import K4D9B.D9.G20
import K4D9B.D9.G21
import K4D9B.D9.G22
import K4D9B.D9.G23
import K4D9B.D9.G24

/-! K4D9B.Step9.P3 — `step9` for parents 75 ≤ k < 100 (split by b3d9/stepsplit/splitstep.py; native, Neon review pending). -/

@[expose] public section
namespace K4D9B.St
open K4D9B

theorem step9_p3 (k : Nat) (h0 : 75 ≤ k) (hk : k < 100) (hv : k ∉ cut9) :
    ∀ Nb ∈ subs 9, 22 ≤ ecnt 9 (bank9.getD k 0) + Nb.length → AttGood 9 (bank9.getD k 0) Nb bank10 := by
  interval_cases k
  · exact absurd (by decide) hv
  · exact K4D9B.D9.G18.g76
  · exact K4D9B.D9.G18.g77
  · exact K4D9B.D9.G18.g78
  · exact K4D9B.D9.G19.g79
  · exact K4D9B.D9.G19.g80
  · exact K4D9B.D9.G19.g81
  · exact K4D9B.D9.G19.g82
  · exact K4D9B.D9.G20.g83
  · exact K4D9B.D9.G20.g84
  · exact K4D9B.D9.G20.g85
  · exact K4D9B.D9.G20.g86
  · exact K4D9B.D9.G21.g87
  · exact K4D9B.D9.G21.g88
  · exact K4D9B.D9.G21.g89
  · exact K4D9B.D9.G21.g90
  · exact K4D9B.D9.G22.g91
  · exact K4D9B.D9.G22.g92
  · exact K4D9B.D9.G22.g93
  · exact K4D9B.D9.G22.g94
  · exact K4D9B.D9.G23.g95
  · exact K4D9B.D9.G23.g96
  · exact K4D9B.D9.G23.g97
  · exact K4D9B.D9.G23.g98
  · exact K4D9B.D9.G24.g99

end K4D9B.St
end
