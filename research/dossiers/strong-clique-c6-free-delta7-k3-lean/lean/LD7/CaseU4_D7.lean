/-
  `LD7/CaseU4_D7.lean`: Barrier 5 (`|U| = 4`, `7 ≤ Δ`) top-level dispatcher,
  routing `8 ≤ Δ` to `LD8.case_U_eq_4_d8`, `K₃` to `LD10.case_U_eq_4_k3_killer`,
  and non-`K₃` (`Δ = 7`, `compHalfSum = 0` or `eC₀ ≤ 2`) to `case_U_eq_4_eC0_le_two_d7`.
-/

import LD7.CaseU4_P3_D7
import LD8.CaseU4_D8
import LD10.CaseU4_K3

namespace LD7

open scoped Classical
open SimpleGraph CCKP43 LD3 LD8 LD10

/-- Case `|U| = 4` for `7 ≤ Δ` (`CRITIQUE_1D.md` `MINOR-3` direct `hTB` signature). -/
theorem case_U_eq_4_d7 {V : Type*} [Fintype V] (G : SimpleGraph V) {Δ : ℕ}
    (hΔ : 7 ≤ Δ) (hdeg : ∀ v : V, G.degree v ≤ Δ) (hC6 : IsC6Free G)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S) {U : Finset V}
    (hU : U.card = 4)
    (hTB : U.card + compHalfSum (edgeInducedGraph G S hS.1) U ≤ 5) :
    S.card ≤ 5 * Δ - 10 := by
  by_cases h8 : 8 ≤ Δ
  · exact LD8.case_U_eq_4_d8 G h8 hdeg hC6 hS hU hTB
  · have hΔ7 : Δ = 7 := by omega
    subst hΔ7
    by_cases h0 : compHalfSum (edgeInducedGraph G S hS.1) U = 0
    · exact case_U_eq_4_eC0_le_two_d7 G hdeg hC6 hS hU (by omega) (Or.inl h0)
    · have h1 : compHalfSum (edgeInducedGraph G S hS.1) U = 1 := by omega
      obtain ⟨C₀, hdisj, hC_le3, _, hdel, hout, hsplit⟩ :=
        LD10.exists_unique_comp_k3_or_le_two (edgeInducedGraph G S hS.1) U h1
      rcases hsplit with he2 | ⟨p, q, r, hpq, hpr, hqr, hC_eq, hpq_H, hqr_H, hrp_H⟩
      · exact case_U_eq_4_eC0_le_two_d7 G hdeg hC6 hS hU (by omega)
          (Or.inr ⟨C₀, hdisj, hC_le3, hdel, he2⟩)
      · exact LD10.case_U_eq_4_k3_killer (by omega : 7 ≤ 7) hdeg hC6 hS hU hdisj
          hpq hpr hqr hC_eq hpq_H hqr_H hrp_H hout

end LD7