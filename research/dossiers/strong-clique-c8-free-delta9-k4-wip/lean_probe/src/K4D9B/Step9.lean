module

public import K4D9B.Step9.P0
public import K4D9B.Step9.P1
public import K4D9B.Step9.P2
public import K4D9B.Step9.P3
public import K4D9B.Step9.P4
public import K4D9B.Step9.P5
public import K4D9B.Step9.P6
public import K4D9B.Step9.P7
public import K4D9B.Step9.P8
public import K4D9B.Step9.P9
public import K4D9B.Step9.P10
public import K4D9B.Step9.P11
public import K4D9B.Step9.P12
public import K4D9B.Step9.P13
public import K4D9B.Step9.P14
public import K4D9B.Step9.P15

/-! K4D9B.Step9 — dispatch of `step9` over the range modules Step9.P* (split by b3d9/stepsplit/splitstep.py; native, Neon review pending). -/

@[expose] public section
namespace K4D9B.St
open K4D9B

theorem step9 (k : Nat) (hk : k < 397) (hv : k ∉ cut9) :
    ∀ Nb ∈ subs 9, 22 ≤ ecnt 9 (bank9.getD k 0) + Nb.length → AttGood 9 (bank9.getD k 0) Nb bank10 := by
  by_cases h0 : k < 25
  · exact step9_p0 k (by omega) h0 hv
  by_cases h1 : k < 50
  · exact step9_p1 k (by omega) h1 hv
  by_cases h2 : k < 75
  · exact step9_p2 k (by omega) h2 hv
  by_cases h3 : k < 100
  · exact step9_p3 k (by omega) h3 hv
  by_cases h4 : k < 125
  · exact step9_p4 k (by omega) h4 hv
  by_cases h5 : k < 150
  · exact step9_p5 k (by omega) h5 hv
  by_cases h6 : k < 175
  · exact step9_p6 k (by omega) h6 hv
  by_cases h7 : k < 200
  · exact step9_p7 k (by omega) h7 hv
  by_cases h8 : k < 225
  · exact step9_p8 k (by omega) h8 hv
  by_cases h9 : k < 250
  · exact step9_p9 k (by omega) h9 hv
  by_cases h10 : k < 275
  · exact step9_p10 k (by omega) h10 hv
  by_cases h11 : k < 300
  · exact step9_p11 k (by omega) h11 hv
  by_cases h12 : k < 325
  · exact step9_p12 k (by omega) h12 hv
  by_cases h13 : k < 350
  · exact step9_p13 k (by omega) h13 hv
  by_cases h14 : k < 375
  · exact step9_p14 k (by omega) h14 hv
  exact step9_p15 k (by omega) hk hv

end K4D9B.St
end
