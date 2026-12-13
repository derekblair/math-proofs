/-
  `LD8/CaseU4_D8.lean`: Barrier 4 (`|U| = 4`, `8 ≤ Δ`) top-level dispatcher,
  routing `compHalfSum = 0` and non-`K₃` (`eC₀ ≤ 2`) to `u4_algebraic_d8` and
  `K₃` (`eC₀ = 3`) to `LD10.case_U_eq_4_k3_killer` (`PROOF_1C_D8.md` §4).
-/

import LD8.CaseU4_Algebra_D8
import LD10.CaseU4_K3

namespace LD8

open scoped Classical
open SimpleGraph CCKP43 LD3 LD10

theorem case_U_eq_4_d8 {V : Type*} [Fintype V] (G : SimpleGraph V) {Δ : ℕ}
    (hΔ : 8 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ) (hC6 : IsC6Free G)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S) {U : Finset V}
    (hU : U.card = 4)
    (hTB : U.card + compHalfSum (edgeInducedGraph G S hS.1) U ≤ 5) :
    S.card ≤ 5 * Δ - 10 := by
  by_cases h0 : compHalfSum (edgeInducedGraph G S hS.1) U = 0
  · have hdel0 := delGraph_edges_zero_of_compHalfSum_zero (edgeInducedGraph G S hS.1) U h0
    have hC0_edges :
        ((edgeInducedGraph G S hS.1).induce ((∅ : Finset V) : Set V)).edgeFinset.card = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun e _ => by
        induction e using Sym2.ind with | _ x _ => exact Finset.notMem_empty x.1 x.2)
    exact u4_algebraic_d8 hΔ hdeg hC6 hS hU (Finset.disjoint_empty_right U) (by simp)
      (by rw [hdel0, hC0_edges]) (by rw [hC0_edges]; omega)
  · have h1 : compHalfSum (edgeInducedGraph G S hS.1) U = 1 := by omega
    obtain ⟨C₀, hdisj, hC_le3, _, hdel, hout, hsplit⟩ :=
      LD10.exists_unique_comp_k3_or_le_two (edgeInducedGraph G S hS.1) U h1
    rcases hsplit with he2 | ⟨p, q, r, hpq, hpr, hqr, hC_eq, hpq_H, hqr_H, hrp_H⟩
    · exact u4_algebraic_d8 hΔ hdeg hC6 hS hU hdisj hC_le3 hdel he2
    · exact LD10.case_U_eq_4_k3_killer (by omega : 7 ≤ Δ) hdeg hC6 hS hU hdisj
        hpq hpr hqr hC_eq hpq_H hqr_H hrp_H hout

end LD8
