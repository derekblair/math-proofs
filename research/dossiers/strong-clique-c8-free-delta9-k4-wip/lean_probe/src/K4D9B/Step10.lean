module

public import K4D9B.Step10.P0
public import K4D9B.Step10.P1
public import K4D9B.Step10.P2
public import K4D9B.Step10.P3
public import K4D9B.Step10.P4
public import K4D9B.Step10.P5
public import K4D9B.Step10.P6
public import K4D9B.Step10.P7
public import K4D9B.Step10.P8
public import K4D9B.Step10.P9
public import K4D9B.Step10.P10
public import K4D9B.Step10.P11
public import K4D9B.Step10.P12

/-! K4D9B.Step10 — dispatch of `step10` over the range modules Step10.P* (split by b3d9/stepsplit/splitstep.py; native, Neon review pending). -/

@[expose] public section
namespace K4D9B.St
open K4D9B

theorem step10 (k : Nat) (hk : k < 307) (hv : k ∉ cut10) :
    ∀ Nb ∈ subs 10, 25 ≤ ecnt 10 (bank10.getD k 0) + Nb.length → AttGood 10 (bank10.getD k 0) Nb bank11 := by
  by_cases h0 : k < 25
  · exact step10_p0 k (by omega) h0 hv
  by_cases h1 : k < 50
  · exact step10_p1 k (by omega) h1 hv
  by_cases h2 : k < 75
  · exact step10_p2 k (by omega) h2 hv
  by_cases h3 : k < 100
  · exact step10_p3 k (by omega) h3 hv
  by_cases h4 : k < 125
  · exact step10_p4 k (by omega) h4 hv
  by_cases h5 : k < 150
  · exact step10_p5 k (by omega) h5 hv
  by_cases h6 : k < 175
  · exact step10_p6 k (by omega) h6 hv
  by_cases h7 : k < 200
  · exact step10_p7 k (by omega) h7 hv
  by_cases h8 : k < 225
  · exact step10_p8 k (by omega) h8 hv
  by_cases h9 : k < 250
  · exact step10_p9 k (by omega) h9 hv
  by_cases h10 : k < 275
  · exact step10_p10 k (by omega) h10 hv
  by_cases h11 : k < 300
  · exact step10_p11 k (by omega) h11 hv
  exact step10_p12 k (by omega) hk hv

end K4D9B.St
end
