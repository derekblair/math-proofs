module

public import K4D10S.CH.N12L12S0

public section
set_option maxRecDepth 200000
namespace K4D10S.CS.N12L12
open K4D10S.CS
/-- Lemma CH(12) for L = 12: no C8-free graph on 0…11 with min degree ≥ 4 contains the cycle 0,1,…,11. -/
theorem ch (g : Nat → Nat → Bool) (hsym : ∀ a b, g a b = g b a) (hloop : ∀ a, g a a = false)
    (hdeg : ∀ v, v < 12 → 4 ≤ ((List.range 12).filter (g v)).length) (hfree : C8free 12 g)
    (hc : ∀ i, i < 12 → g i ((i + 1) % 12) = true) : False := by
  have hn : 12 ≤ 16 := by decide
  have hI : Inv g (cyc 12) 0 := cyc_inv g hsym 12 (by decide) hc
  have hI' : Inv g 98179237059457743736547782553104633635712789878732556290 0 := hI
  exact (chk_sound 12 hn g hsym hloop hdeg hfree s0_t 98179237059457743736547782553104633635712789878732556290 0 · s0_ok) hI'
end K4D10S.CS.N12L12
end
