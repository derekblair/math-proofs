module

public import K4D10S.CH.N10L10S0

public section
set_option maxRecDepth 200000
namespace K4D10S.CS.N10L10
open K4D10S.CS
/-- Lemma CH(10) for L = 10: no C8-free graph on 0…9 with min degree ≥ 4 contains the cycle 0,1,…,9. -/
theorem ch (g : Nat → Nat → Bool) (hsym : ∀ a b, g a b = g b a) (hloop : ∀ a, g a a = false)
    (hdeg : ∀ v, v < 10 → 4 ≤ ((List.range 10).filter (g v)).length) (hfree : C8free 10 g)
    (hc : ∀ i, i < 10 → g i ((i + 1) % 10) = true) : False := by
  have hn : 10 ≤ 16 := by decide
  have hI : Inv g (cyc 10) 0 := cyc_inv g hsym 10 (by decide) hc
  have hI' : Inv g 5731509298398747219325158082687721855917556226 0 := hI
  exact (chk_sound 10 hn g hsym hloop hdeg hfree s0_t 5731509298398747219325158082687721855917556226 0 · s0_ok) hI'
end K4D10S.CS.N10L10
end
