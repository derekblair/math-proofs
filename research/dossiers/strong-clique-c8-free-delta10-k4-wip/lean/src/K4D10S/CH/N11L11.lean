module

public import K4D10S.CH.N11L11S0

public section
set_option maxRecDepth 200000
namespace K4D10S.CS.N11L11
open K4D10S.CS
/-- Lemma CH(11) for L = 11: no C8-free graph on 0…10 with min degree ≥ 4 contains the cycle 0,1,…,10. -/
theorem ch (g : Nat → Nat → Bool) (hsym : ∀ a b, g a b = g b a) (hloop : ∀ a, g a a = false)
    (hdeg : ∀ v, v < 11 → 4 ≤ ((List.range 11).filter (g v)).length) (hfree : C8free 11 g)
    (hc : ∀ i, i < 11 → g i ((i + 1) % 11) = true) : False := by
  have hn : 11 ≤ 16 := by decide
  have hI : Inv g (cyc 11) 0 := cyc_inv g hsym 11 (by decide) hc
  have hI' : Inv g 749778885122389692613183435381328796079169930068994 0 := hI
  exact (chk_sound 11 hn g hsym hloop hdeg hfree s0_t 749778885122389692613183435381328796079169930068994 0 · s0_ok) hI'
end K4D10S.CS.N11L11
end
