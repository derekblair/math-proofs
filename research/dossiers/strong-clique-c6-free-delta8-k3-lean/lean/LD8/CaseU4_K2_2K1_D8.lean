/-
  `LD8/CaseU4_K2_2K1_D8.lean`: Structural subcase eliminator `u4_k2_2k1_contra` (`K₂ + 2K₁`)
  for Barrier 4 (`|U| = 4`, `eC₀ ≤ 2`, `8 ≤ Δ`). Does NOT import `LD10.CaseU4_K3`.
-/

import LD8.CaseU4_Cases_D8

namespace LD8

open scoped Classical
open SimpleGraph CCKP43 LD3 LD10

private lemma u4_k2_c2_pair {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hC6 : IsC6Free G) {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U C₀ I₀ : Finset V} (hU_C : Disjoint U C₀) (hU_I : Disjoint U I₀) (hC_I : Disjoint C₀ I₀)
    (hC_le3 : C₀.card ≤ 3)
    (hH3_all : ∀ x ∈ U, 3 ≤ ((edgeInducedGraph G S hS.1).neighborFinset x ∩ I₀).card)
    {a b d : V} (ha : a ∈ U) (hb : b ∈ U) (hd : d ∈ U)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (hnad : ¬G.Adj a d) (hnbd : ¬G.Adj b d)
    (ha2 : (G.neighborFinset a ∩ C₀).card = 2) (hb2 : (G.neighborFinset b ∩ C₀).card = 2) : False := by
  have huI : ∀ u ∈ U, u ∉ I₀ := fun u hu h => Finset.disjoint_left.mp hU_I hu h
  have hinc := Finset.card_union_add_card_inter (G.neighborFinset a ∩ C₀) (G.neighborFinset b ∩ C₀)
  have hun : ((G.neighborFinset a ∩ C₀) ∪ (G.neighborFinset b ∩ C₀)).card ≤ C₀.card :=
    Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
  obtain ⟨c₀, hc0⟩ := Finset.card_pos.mp
    (by omega : 0 < ((G.neighborFinset a ∩ C₀) ∩ (G.neighborFinset b ∩ C₀)).card)
  have hc0' := Finset.mem_inter.mp hc0
  have hc0a := Finset.mem_inter.mp hc0'.1; have hc0b := Finset.mem_inter.mp hc0'.2
  have hi_ad : 1 ≤ (G.neighborFinset a ∩ G.neighborFinset d ∩ I₀).card := by
    have := hH3_all a ha; have := hH3_all d hd
    rcases inter_ge_of_nonadj_ld8 hC6 hS had hnad (huI a ha) (huI d hd) with h | h <;> omega
  have hi_bd : 2 ≤ (G.neighborFinset b ∩ G.neighborFinset d ∩ I₀).card := by
    have := hH3_all b hb; have := hH3_all d hd
    rcases inter_ge_of_nonadj_ld8 hC6 hS hbd hnbd (huI b hb) (huI d hd) with h | h <;> omega
  exact u4_c0_shared_pair_c6 hC6 hU_C hU_I hC_I ha hb hd hab had hbd hc0a.2
    ((mem_neighborFinset G a c₀).mp hc0a.1) ((mem_neighborFinset G b c₀).mp hc0b.1) hi_ad hi_bd

private lemma u4_k2_hw_contra {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hC6 : IsC6Free G) (hdeg8 : ∀ w, G.degree w ≤ 8) {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U C₀ I₀ : Finset V} (hU_C : Disjoint U C₀) (hU_I : Disjoint U I₀) (hC_I : Disjoint C₀ I₀)
    {p q r : V} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hC_eq : C₀ = {p, q, r})
    (hpq_H : (edgeInducedGraph G S hS.1).Adj p q) (hqr_H : (edgeInducedGraph G S hS.1).Adj q r)
    {c d w : V} (hc : c ∈ U) (hd : d ∈ U) (hw : w ∈ U)
    (hcd : c ≠ d) (hwc : w ≠ c) (hwd : w ≠ d) (hndw : ¬G.Adj d w) (hncw : ¬G.Adj c w)
    (hcc2 : (G.neighborFinset c ∩ C₀).card = 2)
    (hHc4 : 4 ≤ ((edgeInducedGraph G S hS.1).neighborFinset c ∩ I₀).card)
    (hHd7 : 7 ≤ ((edgeInducedGraph G S hS.1).neighborFinset d ∩ I₀).card)
    (hGw8 : (G.neighborFinset w ∩ I₀).card + 1 + (G.neighborFinset w ∩ C₀).card ≤ 8)
    (hrxw0 : ((G.neighborFinset w \ (edgeInducedGraph G S hS.1).neighborFinset w) ∩ I₀).card = 0)
    (h2wd : 2 ≤ (((edgeInducedGraph G S hS.1).neighborFinset w ∩ I₀) \ (G.neighborFinset d ∩ I₀)).card) :
    False := by
  have huI : ∀ u ∈ U, u ∉ I₀ := fun u hu h => Finset.disjoint_left.mp hU_I hu h
  have hdw1 : (((edgeInducedGraph G S hS.1).neighborFinset d ∩ I₀) \ (G.neighborFinset w ∩ I₀)).card ≤ 1 := by
    rcases u4_pair_miss_le_one hC6 hS hwd.symm hndw (huI d hd) (huI w hw) with h | h
    · exact h
    · omega
  by_cases hwc1 : (((edgeInducedGraph G S hS.1).neighborFinset w ∩ I₀) \ (G.neighborFinset c ∩ I₀)).card ≤ 1
  · have hmb := u4_miss_arrow_bound hC6 hS hU_I hw hc hd hwc hwd hcd hwc1 hdw1
    dsimp only at hmb; omega
  · have hcw1 : (((edgeInducedGraph G S hS.1).neighborFinset c ∩ I₀) \ (G.neighborFinset w ∩ I₀)).card ≤ 1 := by
      rcases u4_pair_miss_le_one hC6 hS hwc (fun h => hncw h.symm) (huI w hw) (huI c hc) with h | h
      · omega
      · exact h
    have hi_wd : 6 ≤ (G.neighborFinset w ∩ G.neighborFinset d ∩ I₀).card := by
      have := inter_sdiff_lb_ld8 hS I₀ w d; omega
    have hi_wc : 3 ≤ (G.neighborFinset w ∩ G.neighborFinset c ∩ I₀).card := by
      have := inter_sdiff_lb_ld8 hS I₀ w c; omega
    have hsum := k33_pair_sum_le_ld8 hC6 hU_I hc hd hw hcd hwc.symm hwd.symm
    have hGw7 : 7 ≤ (G.neighborFinset w ∩ I₀).card := by omega
    have hHw7 : 7 ≤ ((edgeInducedGraph G S hS.1).neighborFinset w ∩ I₀).card := by
      have := card_G_eq_H_of_ex0_ld8 hS I₀ hrxw0; omega
    have hcw0 : (G.neighborFinset w ∩ C₀).card = 0 := by omega
    have hcw2 : 2 ≤ (G.neighborFinset c ∩ G.neighborFinset w ∩ I₀).card := by
      have heq_cw : G.neighborFinset c ∩ G.neighborFinset w ∩ I₀ =
          G.neighborFinset w ∩ G.neighborFinset c ∩ I₀ := by
        ext z; simp only [Finset.mem_inter]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h2, h1⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h2, h1⟩, h3⟩⟩
      rw [heq_cw]; omega
    exact u4_c0_p3_d8_v0 hC6 hdeg8 hS hU_C hU_I hC_I hpq hpr hqr hC_eq hpq_H hqr_H
      hc hw hwc.symm (by omega) hcw0 hHw7 hcw2

private lemma u4_k2_h34_contra {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hC6 : IsC6Free G) {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U C₀ I₀ : Finset V} (hU_C : Disjoint U C₀) (hU_I : Disjoint U I₀) (hC_I : Disjoint C₀ I₀)
    {v₁ v₂ v₃ v₄ c d : V} (hv1 : v₁ ∈ U) (hv2 : v₂ ∈ U) (hc : c ∈ U) (hd : d ∈ U)
    (hU_eq : U = {v₁, v₂, v₃, v₄})
    (h12 : v₁ ≠ v₂) (hcd : c ≠ d) (hc1 : c ≠ v₁) (hc2 : c ≠ v₂) (hd1 : d ≠ v₁) (hd2 : d ≠ v₂)
    (hnc1 : ¬G.Adj c v₁) (hnc2 : ¬G.Adj c v₂) (hnd1 : ¬G.Adj d v₁) (hnd2 : ¬G.Adj d v₂) (hncd : ¬G.Adj c d)
    (hC_le3 : C₀.card ≤ 3)
    (hC_p3 : (G.neighborFinset v₁ ∩ C₀).card = 3 ∨ (G.neighborFinset v₂ ∩ C₀).card = 3 ∨
      (G.neighborFinset v₃ ∩ C₀).card = 3 ∨ (G.neighborFinset v₄ ∩ C₀).card = 3 ∨
      2 ≤ ((edgeInducedGraph G S hS.1).induce (C₀ : Set V)).edgeFinset.card →
      ∃ p q r, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ C₀ = {p, q, r} ∧
        (edgeInducedGraph G S hS.1).Adj p q ∧ (edgeInducedGraph G S hS.1).Adj q r)
    (hcx2 : ∀ x ∈ U, (G.neighborFinset x ∩ C₀).card ≤ 2)
    (hH3_all : ∀ x ∈ U, 3 ≤ ((edgeInducedGraph G S hS.1).neighborFinset x ∩ I₀).card)
    {ex : V → ℕ} (hcd_ex : ex c + ex v₁ + ex v₂ + ex d ≤ 2)
    (h2_d8 : ∀ x ∈ U, 2 ≤ ex x →
      2 ≤ ((edgeInducedGraph G S hS.1).induce (C₀ : Set V)).edgeFinset.card ∧ ∀ w, G.degree w ≤ 8)
    (hG_d8_12 : 2 ≤ ex v₃ ∨ 2 ≤ ex v₄ →
      (G.neighborFinset v₁ ∩ I₀).card + 1 + (G.neighborFinset v₁ ∩ C₀).card ≤ 8 ∧
      (G.neighborFinset v₂ ∩ I₀).card + 1 + (G.neighborFinset v₂ ∩ C₀).card ≤ 8)
    (hrx_le : ∀ x ∈ U, ((G.neighborFinset x \ (edgeInducedGraph G S hS.1).neighborFinset x) ∩ I₀).card ≤ ex x)
    (hHc4 : ((edgeInducedGraph G S hS.1).neighborFinset c ∩ I₀).card ≤ 4)
    (hH_lb1 : 7 - (G.neighborFinset v₁ ∩ C₀).card - ex v₁ ≤ ((edgeInducedGraph G S hS.1).neighborFinset v₁ ∩ I₀).card)
    (hH_lb2 : 7 - (G.neighborFinset v₂ ∩ C₀).card - ex v₂ ≤ ((edgeInducedGraph G S hS.1).neighborFinset v₂ ∩ I₀).card)
    (hc_lb : 8 - (G.neighborFinset c ∩ C₀).card - ex c ≤ ((edgeInducedGraph G S hS.1).neighborFinset c ∩ I₀).card)
    (hd_lb : 8 - (G.neighborFinset d ∩ C₀).card - ex d ≤ ((edgeInducedGraph G S hS.1).neighborFinset d ∩ I₀).card) :
    False := by
  have huI : ∀ u ∈ U, u ∉ I₀ := fun u hu h => Finset.disjoint_left.mp hU_I hu h
  have hcc := hcx2 c hc; have hcd_cx := hcx2 d hd; have hcx1 := hcx2 v₁ hv1; have hcx2' := hcx2 v₂ hv2
  have hex_c2 : ex c = 2 := by omega
  have hcx1_1 : (G.neighborFinset v₁ ∩ C₀).card ≤ 1 := by
    by_contra hgt
    exact u4_k2_c2_pair hC6 hS hU_C hU_I hC_I hC_le3 hH3_all hc hv1 hd hc1 hcd hd1.symm
      hncd (fun h => hnd1 h.symm) (by omega) (by omega)
  have hcx2_1 : (G.neighborFinset v₂ ∩ C₀).card ≤ 1 := by
    by_contra hgt
    exact u4_k2_c2_pair hC6 hS hU_C hU_I hC_I hC_le3 hH3_all hc hv2 hd hc2 hcd hd2.symm
      hncd (fun h => hnd2 h.symm) (by omega) (by omega)
  have hcd_cx1 : (G.neighborFinset d ∩ C₀).card ≤ 1 := by
    by_contra hgt
    exact u4_k2_c2_pair hC6 hS hU_C hU_I hC_I hC_le3 hH3_all hc hd hv1 hcd hc1 hd1 hnc1 hnd1
      (by omega) (by omega)
  have hH1_6 : 6 ≤ ((edgeInducedGraph G S hS.1).neighborFinset v₁ ∩ I₀).card := by omega
  have hH2_6 : 6 ≤ ((edgeInducedGraph G S hS.1).neighborFinset v₂ ∩ I₀).card := by omega
  have hHd_7 : 7 ≤ ((edgeInducedGraph G S hS.1).neighborFinset d ∩ I₀).card := by omega
  have hex2_34 : 2 ≤ ex v₃ ∨ 2 ≤ ex v₄ := by
    have hc_mem := hc
    simp only [hU_eq, Finset.mem_insert, Finset.mem_singleton] at hc_mem
    rcases hc_mem with h | h | h | h
    · exact absurd h hc1
    · exact absurd h hc2
    · left; rw [← h]; omega
    · right; rw [← h]; omega
  obtain ⟨hG1_d8, hG2_d8⟩ := hG_d8_12 hex2_34
  have h2C := (h2_d8 c hc (by omega)).1
  have hdeg8 := (h2_d8 c hc (by omega)).2
  obtain ⟨p, q, r, hpq, hpr, hqr, hC_eq, hpq_H, hqr_H⟩ :=
    hC_p3 (Or.inr (Or.inr (Or.inr (Or.inr h2C))))
  by_cases hcd0 : (G.neighborFinset d ∩ C₀).card = 0
  · have hcd2 : 2 ≤ (G.neighborFinset c ∩ G.neighborFinset d ∩ I₀).card := by
      rcases inter_ge_of_nonadj_ld8 hC6 hS hcd hncd (huI c hc) (huI d hd) with h | h <;> omega
    exact u4_c0_p3_d8_v0 hC6 hdeg8 hS hU_C hU_I hC_I hpq hpr hqr hC_eq hpq_H hqr_H
      hc hd hcd (by omega) hcd0 hHd_7 hcd2
  · have hGd_le7 : (G.neighborFinset d ∩ I₀).card ≤ 7 := by
      have hdisj_ci : Disjoint (G.neighborFinset d ∩ I₀) (G.neighborFinset d ∩ C₀) :=
        Finset.disjoint_left.mpr fun z h1 h2 =>
          Finset.disjoint_left.mp hC_I (Finset.mem_inter.mp h2).2 (Finset.mem_inter.mp h1).2
      have hu := Finset.card_union_of_disjoint hdisj_ci
      have hsub : (G.neighborFinset d ∩ I₀) ∪ (G.neighborFinset d ∩ C₀) ⊆ G.neighborFinset d :=
        Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
      have hle := Finset.card_le_card hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
      have hd8 := hdeg8 d
      omega
    have hrxd0 : ((G.neighborFinset d \ (edgeInducedGraph G S hS.1).neighborFinset d) ∩ I₀).card = 0 := by
      have := hrx_le d hd; omega
    have hrx1_0 : ((G.neighborFinset v₁ \ (edgeInducedGraph G S hS.1).neighborFinset v₁) ∩ I₀).card = 0 := by
      have := hrx_le v₁ hv1; omega
    have hrx2_0 : ((G.neighborFinset v₂ \ (edgeInducedGraph G S hS.1).neighborFinset v₂) ∩ I₀).card = 0 := by
      have := hrx_le v₂ hv2; omega
    have hGd_eq := card_G_eq_H_of_ex0_ld8 hS I₀ hrxd0
    by_cases h2_1 : 2 ≤ (((edgeInducedGraph G S hS.1).neighborFinset v₁ ∩ I₀) \ (G.neighborFinset d ∩ I₀)).card
    · exact u4_k2_hw_contra hC6 hdeg8 hS hU_C hU_I hC_I hpq hpr hqr hC_eq hpq_H hqr_H
        hc hd hv1 hcd hc1.symm hd1.symm hnd1 hnc1 (by omega) (by omega) hHd_7 hG1_d8 hrx1_0 h2_1
    · by_cases h2_2 : 2 ≤ (((edgeInducedGraph G S hS.1).neighborFinset v₂ ∩ I₀) \ (G.neighborFinset d ∩ I₀)).card
      · exact u4_k2_hw_contra hC6 hdeg8 hS hU_C hU_I hC_I hpq hpr hqr hC_eq hpq_H hqr_H
          hc hd hv2 hcd hc2.symm hd2.symm hnd2 hnc2 (by omega) (by omega) hHd_7 hG2_d8 hrx2_0 h2_2
      · have hi_1d : 5 ≤ (G.neighborFinset d ∩ G.neighborFinset v₁ ∩ I₀).card := by
          have := inter_sdiff_lb_ld8 hS I₀ d v₁; omega
        have hi_2d : 5 ≤ (G.neighborFinset d ∩ G.neighborFinset v₂ ∩ I₀).card := by
          have := inter_sdiff_lb_ld8 hS I₀ d v₂; omega
        have hsum := k33_pair_sum_le_ld8 hC6 hU_I hv1 hv2 hd h12 hd1.symm hd2.symm
        omega

theorem u4_k2_2k1_contra {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hC6 : IsC6Free G) {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U C₀ I₀ : Finset V} (hU_C : Disjoint U C₀) (hU_I : Disjoint U I₀) (hC_I : Disjoint C₀ I₀)
    {v₁ v₂ v₃ v₄ : V} (hv1 : v₁ ∈ U) (hv2 : v₂ ∈ U) (hv3 : v₃ ∈ U) (hv4 : v₄ ∈ U)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (hU_eq : U = {v₁, v₂, v₃, v₄}) (e12 : G.Adj v₁ v₂)
    (hn13 : ¬G.Adj v₁ v₃) (hn14 : ¬G.Adj v₁ v₄) (hn23 : ¬G.Adj v₂ v₃) (hn24 : ¬G.Adj v₂ v₄) (hn34 : ¬G.Adj v₃ v₄)
    (hC_le3 : C₀.card ≤ 3)
    (hC_p3 : (G.neighborFinset v₁ ∩ C₀).card = 3 ∨ (G.neighborFinset v₂ ∩ C₀).card = 3 ∨
      (G.neighborFinset v₃ ∩ C₀).card = 3 ∨ (G.neighborFinset v₄ ∩ C₀).card = 3 ∨
      2 ≤ ((edgeInducedGraph G S hS.1).induce (C₀ : Set V)).edgeFinset.card →
      ∃ p q r, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ C₀ = {p, q, r} ∧
        (edgeInducedGraph G S hS.1).Adj p q ∧ (edgeInducedGraph G S hS.1).Adj q r)
    (hcx_le : ∀ x ∈ U, (G.neighborFinset x ∩ C₀).card ≤ 3)
    {ex : V → ℕ} (hex_sum : ex v₁ + ex v₂ + ex v₃ + ex v₄ ≤ 2)
    (h2_d8 : ∀ x ∈ U, 2 ≤ ex x →
      2 ≤ ((edgeInducedGraph G S hS.1).induce (C₀ : Set V)).edgeFinset.card ∧ ∀ w, G.degree w ≤ 8)
    (hG_d8_12 : 2 ≤ ex v₃ ∨ 2 ≤ ex v₄ →
      (G.neighborFinset v₁ ∩ I₀).card + 1 + (G.neighborFinset v₁ ∩ C₀).card ≤ 8 ∧
      (G.neighborFinset v₂ ∩ I₀).card + 1 + (G.neighborFinset v₂ ∩ C₀).card ≤ 8)
    (hrx_le : ∀ x ∈ U, ((G.neighborFinset x \ (edgeInducedGraph G S hS.1).neighborFinset x) ∩ I₀).card ≤ ex x)
    (hH_lb1 : 7 - (G.neighborFinset v₁ ∩ C₀).card - ex v₁ ≤ ((edgeInducedGraph G S hS.1).neighborFinset v₁ ∩ I₀).card)
    (hH_lb2 : 7 - (G.neighborFinset v₂ ∩ C₀).card - ex v₂ ≤ ((edgeInducedGraph G S hS.1).neighborFinset v₂ ∩ I₀).card)
    (hH_lb3 : 8 - (G.neighborFinset v₃ ∩ C₀).card - ex v₃ ≤ ((edgeInducedGraph G S hS.1).neighborFinset v₃ ∩ I₀).card)
    (hH_lb4 : 8 - (G.neighborFinset v₄ ∩ C₀).card - ex v₄ ≤ ((edgeInducedGraph G S hS.1).neighborFinset v₄ ∩ I₀).card) :
    False := by
  have huI : ∀ u ∈ U, u ∉ I₀ := fun u hu h => Finset.disjoint_left.mp hU_I hu h
  by_cases hex3 : (G.neighborFinset v₁ ∩ C₀).card = 3 ∨ (G.neighborFinset v₂ ∩ C₀).card = 3 ∨
      (G.neighborFinset v₃ ∩ C₀).card = 3 ∨ (G.neighborFinset v₄ ∩ C₀).card = 3
  · obtain ⟨p, q, r, hpq, hpr, hqr, hC_eq, hpq_H, hqr_H⟩ := hC_p3 (by
      rcases hex3 with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hqC : q ∈ C₀ := by rw [hC_eq]; simp
    have hcx_nbr : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ¬G.Adj u v → (G.neighborFinset u ∩ C₀).card = 3 →
        2 ≤ ((edgeInducedGraph G S hS.1).neighborFinset u ∩ I₀).card →
        2 ≤ ((edgeInducedGraph G S hS.1).neighborFinset v ∩ I₀).card →
        (G.neighborFinset v ∩ C₀).card = 1 ∧ G.Adj v q := fun u hu v hv huv hnuv h3 hu2 hv2 =>
      u4_c0_p3_cx3_nbr hC6 hS hU_C hU_I hC_I hpq hpr hqr hC_eq hpq_H hqr_H hu hv huv hnuv h3 hu2 hv2
    have hc12 : ∀ {a b}, a ∈ U → b ∈ U → a ≠ b → a ≠ v₃ → a ≠ v₄ → b ≠ v₃ → b ≠ v₄ →
        ¬G.Adj a v₃ → ¬G.Adj a v₄ → ¬G.Adj b v₃ → ¬G.Adj b v₄ →
        (G.neighborFinset a ∩ C₀).card = 3 →
        7 - (G.neighborFinset a ∩ C₀).card - ex a ≤ ((edgeInducedGraph G S hS.1).neighborFinset a ∩ I₀).card →
        7 - (G.neighborFinset b ∩ C₀).card - ex b ≤ ((edgeInducedGraph G S hS.1).neighborFinset b ∩ I₀).card →
        ex a + ex b ≤ 2 → False := fun {a b} ha hb hab ha3 ha4 hb3 hb4 hna3 hna4 hnb3 hnb4 ha_cx3 ha_lb hb_lb hab_ex => by
      have hcx_b := hcx_le b hb; have hcx_3 := hcx_le v₃ hv3; have hcx_4 := hcx_le v₄ hv4
      have hHa2 : 2 ≤ ((edgeInducedGraph G S hS.1).neighborFinset a ∩ I₀).card := by omega
      have hHb2 : 2 ≤ ((edgeInducedGraph G S hS.1).neighborFinset b ∩ I₀).card := by omega
      have hH3_2 : 2 ≤ ((edgeInducedGraph G S hS.1).neighborFinset v₃ ∩ I₀).card := by omega
      have hH4_2 : 2 ≤ ((edgeInducedGraph G S hS.1).neighborFinset v₄ ∩ I₀).card := by omega
      have h3 := hcx_nbr a ha v₃ hv3 ha3 hna3 ha_cx3 hHa2 hH3_2
      have h4 := hcx_nbr a ha v₄ hv4 ha4 hna4 ha_cx3 hHa2 hH4_2
      have hH3_5 : 5 ≤ ((edgeInducedGraph G S hS.1).neighborFinset v₃ ∩ I₀).card := by omega
      have hH4_5 : 5 ≤ ((edgeInducedGraph G S hS.1).neighborFinset v₄ ∩ I₀).card := by omega
      by_cases hea : ex a ≤ 1
      · have hHa3 : 3 ≤ ((edgeInducedGraph G S hS.1).neighborFinset a ∩ I₀).card := by omega
        have hi3 : 1 ≤ (G.neighborFinset v₃ ∩ G.neighborFinset a ∩ I₀).card := by
          rcases inter_ge_of_nonadj_ld8 hC6 hS ha3.symm (fun h => hna3 h.symm) (huI v₃ hv3) (huI a ha) with h | h <;> omega
        have hi4 : 2 ≤ (G.neighborFinset v₄ ∩ G.neighborFinset a ∩ I₀).card := by
          rcases inter_ge_of_nonadj_ld8 hC6 hS ha4.symm (fun h => hna4 h.symm) (huI v₄ hv4) (huI a ha) with h | h <;> omega
        exact u4_c0_shared_pair_c6 hC6 hU_C hU_I hC_I hv3 hv4 ha h34 ha3.symm ha4.symm hqC h3.2 h4.2 hi3 hi4
      · have hHb3 : 3 ≤ ((edgeInducedGraph G S hS.1).neighborFinset b ∩ I₀).card := by omega
        have hi3 : 1 ≤ (G.neighborFinset v₃ ∩ G.neighborFinset b ∩ I₀).card := by
          rcases inter_ge_of_nonadj_ld8 hC6 hS hb3.symm (fun h => hnb3 h.symm) (huI v₃ hv3) (huI b hb) with h | h <;> omega
        have hi4 : 2 ≤ (G.neighborFinset v₄ ∩ G.neighborFinset b ∩ I₀).card := by
          rcases inter_ge_of_nonadj_ld8 hC6 hS hb4.symm (fun h => hnb4 h.symm) (huI v₄ hv4) (huI b hb) with h | h <;> omega
        exact u4_c0_shared_pair_c6 hC6 hU_C hU_I hC_I hv3 hv4 hb h34 hb3.symm hb4.symm hqC h3.2 h4.2 hi3 hi4
    have hc34 : ∀ {c d}, c ∈ U → d ∈ U → c ≠ d → c ≠ v₁ → c ≠ v₂ → d ≠ v₁ → d ≠ v₂ →
        ¬G.Adj c v₁ → ¬G.Adj c v₂ → ¬G.Adj d v₁ → ¬G.Adj d v₂ → ¬G.Adj c d →
        (G.neighborFinset c ∩ C₀).card = 3 →
        8 - (G.neighborFinset c ∩ C₀).card - ex c ≤ ((edgeInducedGraph G S hS.1).neighborFinset c ∩ I₀).card →
        8 - (G.neighborFinset d ∩ C₀).card - ex d ≤ ((edgeInducedGraph G S hS.1).neighborFinset d ∩ I₀).card →
        ex c + ex d ≤ 2 → False := fun {c d} hc hd hcd hc1 hc2 hd1 hd2 hnc1 hnc2 hnd1 hnd2 hncd hc_cx3 hc_lb hd_lb hcd_ex => by
      have hcx_1 := hcx_le v₁ hv1; have hcx_2 := hcx_le v₂ hv2; have hcx_d := hcx_le d hd
      have hHc2 : 2 ≤ ((edgeInducedGraph G S hS.1).neighborFinset c ∩ I₀).card := by omega
      have hH1_2 : 2 ≤ ((edgeInducedGraph G S hS.1).neighborFinset v₁ ∩ I₀).card := by omega
      have hH2_2 : 2 ≤ ((edgeInducedGraph G S hS.1).neighborFinset v₂ ∩ I₀).card := by omega
      have h1 := hcx_nbr c hc v₁ hv1 hc1 hnc1 hc_cx3 hHc2 hH1_2
      have h2 := hcx_nbr c hc v₂ hv2 hc2 hnc2 hc_cx3 hHc2 hH2_2
      have hH1_4 : 4 ≤ ((edgeInducedGraph G S hS.1).neighborFinset v₁ ∩ I₀).card := by omega
      have hH2_4 : 4 ≤ ((edgeInducedGraph G S hS.1).neighborFinset v₂ ∩ I₀).card := by omega
      have hHd3 : 3 ≤ ((edgeInducedGraph G S hS.1).neighborFinset d ∩ I₀).card := by omega
      have hi1 : 1 ≤ (G.neighborFinset v₁ ∩ G.neighborFinset d ∩ I₀).card := by
        rcases inter_ge_of_nonadj_ld8 hC6 hS hd1.symm (fun h => hnd1 h.symm) (huI v₁ hv1) (huI d hd) with h | h <;> omega
      have hi2 : 2 ≤ (G.neighborFinset v₂ ∩ G.neighborFinset d ∩ I₀).card := by
        rcases inter_ge_of_nonadj_ld8 hC6 hS hd2.symm (fun h => hnd2 h.symm) (huI v₂ hv2) (huI d hd) with h | h <;> omega
      exact u4_c0_shared_pair_c6 hC6 hU_C hU_I hC_I hv1 hv2 hd h12 hd1.symm hd2.symm hqC h1.2 h2.2 hi1 hi2
    rcases hex3 with h1 | h2 | h3 | h4
    · exact hc12 hv1 hv2 h12 h13 h14 h23 h24 hn13 hn14 hn23 hn24 h1 hH_lb1 hH_lb2 (by omega)
    · exact hc12 hv2 hv1 h12.symm h23 h24 h13 h14 hn23 hn24 hn13 hn14 h2 hH_lb2 hH_lb1 (by omega)
    · exact hc34 hv3 hv4 h34 h13.symm h23.symm h14.symm h24.symm (fun h => hn13 h.symm)
        (fun h => hn23 h.symm) (fun h => hn14 h.symm) (fun h => hn24 h.symm) hn34 h3 hH_lb3 hH_lb4 (by omega)
    · exact hc34 hv4 hv3 h34.symm h14.symm h24.symm h13.symm h23.symm (fun h => hn14 h.symm)
        (fun h => hn24 h.symm) (fun h => hn13 h.symm) (fun h => hn23 h.symm) (fun h => hn34 h.symm) h4 hH_lb4 hH_lb3 (by omega)
  · push Not at hex3
    have hcx2 : ∀ x ∈ U, (G.neighborFinset x ∩ C₀).card ≤ 2 := fun x hx => by
      have hle3 := hcx_le x hx
      simp only [hU_eq, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> omega
    have hex2_all : ∀ x ∈ U, ex x ≤ 2 := fun x hx => by
      simp only [hU_eq, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> omega
    have hH3_all : ∀ x ∈ U, 3 ≤ ((edgeInducedGraph G S hS.1).neighborFinset x ∩ I₀).card := fun x hx => by
      have h2 := hcx2 x hx; have hx2 := hex2_all x hx
      simp only [hU_eq, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> omega
    have hH12_contra : ∀ {a b}, a ∈ U → b ∈ U → a ≠ b → a ≠ v₃ → a ≠ v₄ → b ≠ v₃ → b ≠ v₄ →
        ¬G.Adj a v₃ → ¬G.Adj a v₄ → ¬G.Adj b v₃ → ¬G.Adj b v₄ →
        ((edgeInducedGraph G S hS.1).neighborFinset a ∩ I₀).card ≤ 4 → ex a + ex b + ex v₃ + ex v₄ ≤ 2 →
        7 - (G.neighborFinset a ∩ C₀).card - ex a ≤ ((edgeInducedGraph G S hS.1).neighborFinset a ∩ I₀).card →
        7 - (G.neighborFinset b ∩ C₀).card - ex b ≤ ((edgeInducedGraph G S hS.1).neighborFinset b ∩ I₀).card → False :=
      fun {a b} ha hb hab ha3 ha4 hb3 hb4 hna3 hna4 hnb3 hnb4 hHa4 hab_ex ha_lb hb_lb => by
      have ha_cx := hcx2 a ha; have hb_cx := hcx2 b hb; have h3_cx := hcx2 v₃ hv3; have h4_cx := hcx2 v₄ hv4
      have hHb5 : 5 ≤ ((edgeInducedGraph G S hS.1).neighborFinset b ∩ I₀).card := by
        by_cases hca : (G.neighborFinset a ∩ C₀).card = 2
        · have hnb2 : (G.neighborFinset b ∩ C₀).card ≤ 1 := by
            by_contra hgt; exact u4_k2_c2_pair hC6 hS hU_C hU_I hC_I hC_le3 hH3_all ha hb hv3 hab ha3 hb3 hna3 hnb3 hca (by omega)
          omega
        · omega
      have hH3_5 : 5 ≤ ((edgeInducedGraph G S hS.1).neighborFinset v₃ ∩ I₀).card := by
        by_cases hca : (G.neighborFinset a ∩ C₀).card = 2
        · have hn32 : (G.neighborFinset v₃ ∩ C₀).card ≤ 1 := by
            by_contra hgt; exact u4_k2_c2_pair hC6 hS hU_C hU_I hC_I hC_le3 hH3_all ha hv3 hv4 ha3 ha4 h34 hna4 hn34 hca (by omega)
          omega
        · omega
      have hH4_5 : 5 ≤ ((edgeInducedGraph G S hS.1).neighborFinset v₄ ∩ I₀).card := by
        by_cases hca : (G.neighborFinset a ∩ C₀).card = 2
        · have hn42 : (G.neighborFinset v₄ ∩ C₀).card ≤ 1 := by
            by_contra hgt; exact u4_k2_c2_pair hC6 hS hU_C hU_I hC_I hC_le3 hH3_all ha hv4 hv3 ha4 ha3 h34.symm hna3 (fun h => hn34 h.symm) hca (by omega)
          omega
        · omega
      have rxb := hrx_le b hb; have rx3 := hrx_le v₃ hv3; have rx4 := hrx_le v₄ hv4
      exact u4_three_indep_sum hC6 hS hU_I hb hv3 hv4 hb3 hb4 h34 hnb3 hn34 hnb4 hHb5 hH3_5 hH4_5 (by omega)
    by_cases h4_1 : ((edgeInducedGraph G S hS.1).neighborFinset v₁ ∩ I₀).card ≤ 4
    · exact hH12_contra hv1 hv2 h12 h13 h14 h23 h24 hn13 hn14 hn23 hn24 h4_1 (by omega) hH_lb1 hH_lb2
    · by_cases h4_2 : ((edgeInducedGraph G S hS.1).neighborFinset v₂ ∩ I₀).card ≤ 4
      · exact hH12_contra hv2 hv1 h12.symm h23 h24 h13 h14 hn23 hn24 hn13 hn14 h4_2 (by omega) hH_lb2 hH_lb1
      · by_cases h4_3 : ((edgeInducedGraph G S hS.1).neighborFinset v₃ ∩ I₀).card ≤ 4
        · exact u4_k2_h34_contra hC6 hS hU_C hU_I hC_I hv1 hv2 hv3 hv4 hU_eq h12 h34 h13.symm h23.symm h14.symm h24.symm
            (fun h => hn13 h.symm) (fun h => hn23 h.symm) (fun h => hn14 h.symm) (fun h => hn24 h.symm) hn34
            hC_le3 hC_p3 hcx2 hH3_all (by omega) h2_d8 hG_d8_12 hrx_le h4_3 hH_lb1 hH_lb2 hH_lb3 hH_lb4
        · by_cases h4_4 : ((edgeInducedGraph G S hS.1).neighborFinset v₄ ∩ I₀).card ≤ 4
          · exact u4_k2_h34_contra hC6 hS hU_C hU_I hC_I hv1 hv2 hv4 hv3 hU_eq h12 h34.symm h14.symm h24.symm h13.symm h23.symm
              (fun h => hn14 h.symm) (fun h => hn24 h.symm) (fun h => hn13 h.symm) (fun h => hn23 h.symm) (fun h => hn34 h.symm)
              hC_le3 hC_p3 hcx2 hH3_all (by omega) h2_d8 hG_d8_12 hrx_le h4_4 hH_lb1 hH_lb2 hH_lb4 hH_lb3
          · let ind : V → V → ℕ := fun a b =>
              if (((edgeInducedGraph G S hS.1).neighborFinset a ∩ I₀) \ (G.neighborFinset b ∩ I₀)).card ≤ 1 then 1 else 0
            have hpair : ∀ {a b}, a ≠ b → ¬G.Adj a b → a ∈ U → b ∈ U → 1 ≤ ind a b + ind b a :=
              fun {a b} hab hnab ha hb => by
              rcases u4_pair_miss_le_one hC6 hS hab hnab (huI a ha) (huI b hb) with h | h <;>
                simp [ind, h]
            have hout2 : ∀ {a b c : V}, a ∈ U → b ∈ U → c ∈ U → a ≠ b → a ≠ c → b ≠ c →
                5 ≤ ((edgeInducedGraph G S hS.1).neighborFinset a ∩ I₀).card → ind a b + ind a c ≤ 1 :=
              fun {a b c} ha hb hc hab hac hbc h5 => by
              by_contra hgt
              have h01 : ∀ x, ind a x = 0 ∨ ind a x = 1 := fun x => by dsimp only [ind]; split_ifs <;> simp
              rcases h01 b with ib | ib <;> rcases h01 c with ic | ic
              · omega
              · omega
              · omega
              · have c1 : (((edgeInducedGraph G S hS.1).neighborFinset a ∩ I₀) \ (G.neighborFinset b ∩ I₀)).card ≤ 1 := by
                  by_contra h; simp [ind, h] at ib
                have c2 : (((edgeInducedGraph G S hS.1).neighborFinset a ∩ I₀) \ (G.neighborFinset c ∩ I₀)).card ≤ 1 := by
                  by_contra h; simp [ind, h] at ic
                exact u4_two_out_arrow_contra hC6 hS hU_I ha hb hc hab hac hbc h5 c1 c2
            have o1 := hout2 hv1 hv3 hv4 h13 h14 h34 (by omega)
            have o2 := hout2 hv2 hv3 hv4 h23 h24 h34 (by omega)
            have o32 := hout2 hv3 hv1 hv2 h13.symm h23.symm h12 (by omega)
            have o34_1 : ind v₃ v₁ + ind v₃ v₄ ≤ 1 := hout2 hv3 hv1 hv4 h13.symm h34 h14 (by omega)
            have o34_2 : ind v₃ v₂ + ind v₃ v₄ ≤ 1 := hout2 hv3 hv2 hv4 h23.symm h34 h24 (by omega)
            have o42 := hout2 hv4 hv1 hv2 h14.symm h24.symm h12 (by omega)
            have o43_1 : ind v₄ v₁ + ind v₄ v₃ ≤ 1 := hout2 hv4 hv1 hv3 h14.symm h34.symm h13 (by omega)
            have o43_2 : ind v₄ v₂ + ind v₄ v₃ ≤ 1 := hout2 hv4 hv2 hv3 h24.symm h34.symm h23 (by omega)
            have h01 : ∀ a b, ind a b = 0 ∨ ind a b = 1 := fun a b => by dsimp only [ind]; split_ifs <;> simp
            have o3 : ind v₃ v₁ + ind v₃ v₂ + ind v₃ v₄ ≤ 1 := by rcases h01 v₃ v₄ with h | h <;> omega
            have o4 : ind v₄ v₁ + ind v₄ v₂ + ind v₄ v₃ ≤ 1 := by rcases h01 v₄ v₃ with h | h <;> omega
            have p13 := hpair h13 hn13 hv1 hv3
            have p14 := hpair h14 hn14 hv1 hv4
            have p23 := hpair h23 hn23 hv2 hv3
            have p24 := hpair h24 hn24 hv2 hv4
            have p34 := hpair h34 hn34 hv3 hv4
            omega

end LD8
