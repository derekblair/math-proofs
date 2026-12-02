module

public import K4D10S.CH.N9L9S0

public section
set_option maxRecDepth 200000
namespace K4D10S.CS.N9L9
open K4D10S.CS
/-- Lemma CH(9) for L = 9: no C8-free graph on 0…8 with min degree ≥ 4 contains the cycle 0,1,…,8. -/
theorem ch (g : Nat → Nat → Bool) (hsym : ∀ a b, g a b = g b a) (hloop : ∀ a, g a a = false)
    (hdeg : ∀ v, v < 9 → 4 ≤ ((List.range 9).filter (g v)).length) (hfree : C8free 9 g)
    (hc : ∀ i, i < 9 → g i ((i + 1) % 9) = true) : False := by
  have hn : 9 ≤ 16 := by decide
  have hI : Inv g (cyc 9) 0 := cyc_inv g hsym 9 (by decide) hc
  have hI' : Inv g 43898086880472395648702192695315324535042 0 := hI
  exact (chk_sound 9 hn g hsym hloop hdeg hfree s0_t 43898086880472395648702192695315324535042 0 · s0_ok) hI'
end K4D10S.CS.N9L9
end
