/-
  `LD7/CaseU4_K2_D7.lean`: Barrier 5 (`|U| = 4`, `Δ = 7`) closure for all graphs `G[U]`
  when `eC₀ ≤ 1` (`C₀.card ≤ 2`, including `K₂ + 2K₁`, `2K₂`, `P₃ + K₁`, `P₄`, `K₃ + K₁`, `K₁,₃`, `4K₁`).
-/

import LD7.CaseU4_Classify
import LD7.CaseU4_4K1_D7

namespace LD7

open scoped Classical
open SimpleGraph CCKP43 LD3 LD8

private lemma u4_k2_2k1_eC0_le1_d7 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hdeg7 : ∀ v : V, G.degree v ≤ 7) (hC6 : IsC6Free G) {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U C₀ I₀ : Finset V} (hU_C : Disjoint U C₀) (hU_I : Disjoint U I₀) (hC_I : Disjoint C₀ I₀)
    (hC_le2 : C₀.card ≤ 2)
    (hC0_edge : ∀ y ∈ U, ∀ c₁ ∈ C₀, G.Adj y c₁ → ∃ c₂ ∈ C₀, c₁ ≠ c₂ ∧ (edgeInducedGraph G S hS.1).Adj c₁ c₂)
    {a b c d : V} (hU : U = {a, b, c, d})
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (he_ab : G.Adj a b) (hn_ac : ¬G.Adj a c) (hn_ad : ¬G.Adj a d)
    (hn_bc : ¬G.Adj b c) (hn_bd : ¬G.Adj b d) (hn_cd : ¬G.Adj c d)
    {ex rxC₀ : V → ℕ}
    (hrx_le : ∀ x ∈ U, rxC₀ x ≤ (G.neighborFinset x ∩ C₀).card ∧
      rxC₀ x + ((G.neighborFinset x \ (edgeInducedGraph G S hS.1).neighborFinset x) ∩ I₀).card ≤ ex x)
    (h_acct : ∀ x ∈ U, ((edgeInducedGraph G S hS.1).neighborFinset x ∩ I₀).card +
      (G.neighborFinset x ∩ U).card + (G.neighborFinset x ∩ C₀).card + ex x = 7 + rxC₀ x)
    (hex_sum : ex a + ex b + ex c + ex d ≤ 2) : False := by
  let H := edgeInducedGraph G S hS.1
  have haU : a ∈ U := hU ▸ by simp
  have hbU : b ∈ U := hU ▸ by simp
  have hcU : c ∈ U := hU ▸ by simp
  have hdU : d ∈ U := hU ▸ by simp
  have hda : (G.neighborFinset a ∩ U).card = 1 := by
    rw [degIn_quad_a_d7 G hU hab hac had hbc hbd hcd, if_pos he_ab, if_neg hn_ac, if_neg hn_ad]
  have hdb : (G.neighborFinset b ∩ U).card = 1 := by
    rw [degIn_quad_b_d7 G hU hab hac had hbc hbd hcd, if_pos he_ab, if_neg hn_bc, if_neg hn_bd]
  have hdc : (G.neighborFinset c ∩ U).card = 0 := by
    rw [degIn_quad_c_d7 G hU hab hac had hbc hbd hcd, if_neg hn_ac, if_neg hn_bc, if_neg hn_cd]
  have hdd : (G.neighborFinset d ∩ U).card = 0 := by
    rw [degIn_quad_d_d7 G hU hab hac had hbc hbd hcd, if_neg hn_ad, if_neg hn_bd, if_neg hn_cd]
  have hcx_le2 : ∀ x ∈ U, (G.neighborFinset x ∩ C₀).card ≤ 2 := fun x _ =>
    (Finset.card_le_card Finset.inter_subset_right).trans hC_le2
  have hH_lb_a : 6 ≤ (H.neighborFinset a ∩ I₀).card + (G.neighborFinset a ∩ C₀).card + ex a := by
    have h1 := h_acct a haU; have h2 := (hrx_le a haU).1; dsimp only [H] at h1 ⊢; omega
  have hH_lb_b : 6 ≤ (H.neighborFinset b ∩ I₀).card + (G.neighborFinset b ∩ C₀).card + ex b := by
    have h1 := h_acct b hbU; have h2 := (hrx_le b hbU).1; dsimp only [H] at h1 ⊢; omega
  have hH_lb_c : 7 ≤ (H.neighborFinset c ∩ I₀).card + (G.neighborFinset c ∩ C₀).card + ex c := by
    have h1 := h_acct c hcU; have h2 := (hrx_le c hcU).1; dsimp only [H] at h1 ⊢; omega
  have hH_lb_d : 7 ≤ (H.neighborFinset d ∩ I₀).card + (G.neighborFinset d ∩ C₀).card + ex d := by
    have h1 := h_acct d hdU; have h2 := (hrx_le d hdU).1; dsimp only [H] at h1 ⊢; omega
  have hHa2 : 2 ≤ (H.neighborFinset a ∩ I₀).card := by have := hcx_le2 a haU; dsimp only [H] at hH_lb_a ⊢; omega
  have hHb2 : 2 ≤ (H.neighborFinset b ∩ I₀).card := by have := hcx_le2 b hbU; dsimp only [H] at hH_lb_b ⊢; omega
  have hHc3 : 3 ≤ (H.neighborFinset c ∩ I₀).card := by have := hcx_le2 c hcU; dsimp only [H] at hH_lb_c ⊢; omega
  have hHd3 : 3 ≤ (H.neighborFinset d ∩ I₀).card := by have := hcx_le2 d hdU; dsimp only [H] at hH_lb_d ⊢; omega
  have hHa3_or_b : 3 ≤ (H.neighborFinset a ∩ I₀).card ∨ 3 ≤ (H.neighborFinset b ∩ I₀).card := by
    have hca := hcx_le2 a haU; have hcb := hcx_le2 b hbU; dsimp only [H] at hH_lb_a hH_lb_b ⊢; omega
  have hdisj_c0 : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∀ c₀ ∈ C₀, G.Adj u c₀ → ¬G.Adj v c₀ := by
    intro u hu v hv huv c₀ hc0 huc hvc
    have p3 : ∀ {u₁ u₂ w : V}, u₁ ∈ U → u₂ ∈ U → w ∈ U → u₁ ≠ u₂ → u₁ ≠ w → u₂ ≠ w →
        ¬G.Adj u₁ w → ¬G.Adj u₂ w → 2 ≤ (H.neighborFinset u₁ ∩ I₀).card →
        3 ≤ (H.neighborFinset u₂ ∩ I₀).card → 3 ≤ (H.neighborFinset w ∩ I₀).card →
        G.Adj u₁ c₀ → G.Adj u₂ c₀ → False :=
      fun hu1 hu2 hw h12 h1w h2w n1w n2w h1 h2 h3 hc1 hc2 =>
        c0_pair_disjoint_nbrs_d7 hC6 hS hU_C hU_I hC_I hu1 hu2 hw h12 h1w h2w n1w n2w hc0 hc1 hc2
          (by dsimp only [H] at h1; exact h1) (by dsimp only [H] at h2; exact h2) (by dsimp only [H] at h3; exact h3)
    have p_ab : G.Adj a c₀ → ¬G.Adj b c₀ := fun hac0 hbc0 => by
      have hHb3_or_a : 3 ≤ (H.neighborFinset b ∩ I₀).card ∨ 3 ≤ (H.neighborFinset a ∩ I₀).card := by
        have := hcx_le2 a haU; have := hcx_le2 b hbU; dsimp only [H] at hH_lb_a hH_lb_b ⊢; omega
      rcases hHb3_or_a with hb3 | ha3
      · exact p3 haU hbU hcU hab hac hbc hn_ac hn_bc hHa2 hb3 hHc3 hac0 hbc0
      · exact p3 hbU haU hcU hab.symm hbc hac hn_bc hn_ac hHb2 ha3 hHc3 hbc0 hac0
    have p_cd : G.Adj c c₀ → ¬G.Adj d c₀ := fun hcc0 hdc0 => by
      rcases hHa3_or_b with ha3 | hb3
      · exact p3 hcU hdU haU hcd hac.symm had.symm (fun z => hn_ac z.symm) (fun z => hn_ad z.symm)
          (by dsimp only [H] at hHc3 ⊢; omega) hHd3 ha3 hcc0 hdc0
      · exact p3 hcU hdU hbU hcd hbc.symm hbd.symm (fun z => hn_bc z.symm) (fun z => hn_bd z.symm)
          (by dsimp only [H] at hHc3 ⊢; omega) hHd3 hb3 hcc0 hdc0
    have hu' : u ∈ ({a, b, c, d} : Finset V) := hU ▸ hu
    have hv' : v ∈ ({a, b, c, d} : Finset V) := hU ▸ hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu' hv'
    rcases hu' with h | h | h | h <;> rw [h] at huc <;> rcases hv' with k | k | k | k <;> rw [k] at hvc
    · exact absurd (h.trans k.symm) huv
    · exact p_ab huc hvc
    · exact p3 haU hcU hdU hac had hcd hn_ad hn_cd hHa2 hHc3 hHd3 huc hvc
    · exact p3 haU hdU hcU had hac hcd.symm hn_ac (fun z => hn_cd z.symm) hHa2 hHd3 hHc3 huc hvc
    · exact p_ab hvc huc
    · exact absurd (h.trans k.symm) huv
    · exact p3 hbU hcU hdU hbc hbd hcd hn_bd hn_cd hHb2 hHc3 hHd3 huc hvc
    · exact p3 hbU hdU hcU hbd hbc hcd.symm hn_bc (fun z => hn_cd z.symm) hHb2 hHd3 hHc3 huc hvc
    · exact p3 haU hcU hdU hac had hcd hn_ad hn_cd hHa2 hHc3 hHd3 hvc huc
    · exact p3 hbU hcU hdU hbc hbd hcd hn_bd hn_cd hHb2 hHc3 hHd3 hvc huc
    · exact absurd (h.trans k.symm) huv
    · exact p_cd huc hvc
    · exact p3 haU hdU hcU had hac hcd.symm hn_ac (fun z => hn_cd z.symm) hHa2 hHd3 hHc3 hvc huc
    · exact p3 hbU hdU hcU hbd hbc hcd.symm hn_bc (fun z => hn_cd z.symm) hHb2 hHd3 hHc3 hvc huc
    · exact p_cd hvc huc
    · exact absurd (h.trans k.symm) huv
  have hcx_sum : (G.neighborFinset a ∩ C₀).card + (G.neighborFinset b ∩ C₀).card +
      (G.neighborFinset c ∩ C₀).card + (G.neighborFinset d ∩ C₀).card ≤ 2 :=
    (sum_cx_le_card_of_disjoint_d7 G hU hab hac had hbc hbd hcd hdisj_c0).trans hC_le2
  have h_kill_cx0 : ∀ x y : V, x ∈ U → y ∈ U → x ≠ y → ¬G.Adj x y →
      (G.neighborFinset x ∩ C₀).card = 0 → 6 ≤ (H.neighborFinset x ∩ I₀).card →
      3 ≤ (H.neighborFinset y ∩ I₀).card → 1 ≤ (G.neighborFinset y ∩ C₀).card → False :=
    fun x y hxU hyU hxy hnxy hcx0 hx6 hy3 hcy1 =>
      quad_cx0_kill_d7 hdeg7 hC6 hS hU_C hU_I hC_I hC0_edge hxU hyU hxy hnxy hcx0
        (by dsimp only [H] at hx6; exact hx6) (by dsimp only [H] at hy3; exact hy3) hcy1
  have hHc5 : 5 ≤ (H.neighborFinset c ∩ I₀).card := by
    by_contra hlt
    have hca : (G.neighborFinset c ∩ C₀).card + ex c ≥ 3 := by dsimp only [H] at hH_lb_c hlt; omega
    have hcc1 : 1 ≤ (G.neighborFinset c ∩ C₀).card := by have := hcx_le2 c hcU; omega
    by_cases hd0 : (G.neighborFinset d ∩ C₀).card = 0
    · exact h_kill_cx0 d c hdU hcU hcd.symm (fun z => hn_cd z.symm) hd0 (by dsimp only [H] at hH_lb_d ⊢; omega) hHc3 hcc1
    · have ha0 : (G.neighborFinset a ∩ C₀).card = 0 := by omega
      have hb0 : (G.neighborFinset b ∩ C₀).card = 0 := by omega
      by_cases hea0 : ex a = 0
      · exact h_kill_cx0 a c haU hcU hac hn_ac ha0 (by dsimp only [H] at hH_lb_a ⊢; omega) hHc3 hcc1
      · have heb0 : ex b = 0 := by omega
        exact h_kill_cx0 b c hbU hcU hbc hn_bc hb0 (by dsimp only [H] at hH_lb_b ⊢; omega) hHc3 hcc1
  have hHd5 : 5 ≤ (H.neighborFinset d ∩ I₀).card := by
    by_contra hlt
    have hdc1 : 1 ≤ (G.neighborFinset d ∩ C₀).card := by have := hcx_le2 d hdU; dsimp only [H] at hH_lb_d hlt; omega
    by_cases hc0 : (G.neighborFinset c ∩ C₀).card = 0
    · exact h_kill_cx0 c d hcU hdU hcd hn_cd hc0 (by dsimp only [H] at hH_lb_c ⊢; omega) hHd3 hdc1
    · have ha0 : (G.neighborFinset a ∩ C₀).card = 0 := by omega
      have hb0 : (G.neighborFinset b ∩ C₀).card = 0 := by omega
      by_cases hea0 : ex a = 0
      · exact h_kill_cx0 a d haU hdU had hn_ad ha0 (by dsimp only [H] at hH_lb_a ⊢; omega) hHd3 hdc1
      · have heb0 : ex b = 0 := by omega
        exact h_kill_cx0 b d hbU hdU hbd hn_bd hb0 (by dsimp only [H] at hH_lb_b ⊢; omega) hHd3 hdc1
  have hHa5_or_b5 : 5 ≤ (H.neighborFinset a ∩ I₀).card ∨ 5 ≤ (H.neighborFinset b ∩ I₀).card := by
    by_contra hnone; push Not at hnone
    have hca_ea : (G.neighborFinset a ∩ C₀).card + ex a ≥ 2 := by dsimp only [H] at hH_lb_a hnone; omega
    have hcb_eb : (G.neighborFinset b ∩ C₀).card + ex b ≥ 2 := by dsimp only [H] at hH_lb_b hnone; omega
    have hc0 : (G.neighborFinset c ∩ C₀).card = 0 := by omega
    have hec0 : ex c = 0 := by omega
    have hHc7 : 6 ≤ (H.neighborFinset c ∩ I₀).card := by dsimp only [H] at hH_lb_c ⊢; omega
    by_cases hca1 : 1 ≤ (G.neighborFinset a ∩ C₀).card
    · have hHa3 : 3 ≤ (H.neighborFinset a ∩ I₀).card := by
        have := hcx_le2 a haU; dsimp only [H] at hH_lb_a ⊢
        by_cases he : ex a = 2
        · omega
        · omega
      exact h_kill_cx0 c a hcU haU hac.symm (fun z => hn_ac z.symm) hc0 hHc7 hHa3 hca1
    · have hcb1 : 1 ≤ (G.neighborFinset b ∩ C₀).card := by omega
      have hHb3 : 3 ≤ (H.neighborFinset b ∩ I₀).card := by
        have := hcx_le2 b hbU; dsimp only [H] at hH_lb_b ⊢; omega
      exact h_kill_cx0 c b hcU hbU hbc.symm (fun z => hn_bc z.symm) hc0 hHc7 hHb3 hcb1
  have r_a : ((G.neighborFinset a \ H.neighborFinset a) ∩ I₀).card ≤ ex a := by
    have := (hrx_le a haU).2; dsimp only [H]; omega
  have r_b : ((G.neighborFinset b \ H.neighborFinset b) ∩ I₀).card ≤ ex b := by
    have := (hrx_le b hbU).2; dsimp only [H]; omega
  have r_c : ((G.neighborFinset c \ H.neighborFinset c) ∩ I₀).card ≤ ex c := by
    have := (hrx_le c hcU).2; dsimp only [H]; omega
  have r_d : ((G.neighborFinset d \ H.neighborFinset d) ∩ I₀).card ≤ ex d := by
    have := (hrx_le d hdU).2; dsimp only [H]; omega
  rcases hHa5_or_b5 with ha5 | hb5
  · dsimp only [H] at ha5 hHc5 hHd5 hH_lb_a hH_lb_c hH_lb_d r_a r_c r_d
    exact u4_three_indep_sum hC6 hS hU_I haU hcU hdU hac had hcd hn_ac hn_cd hn_ad ha5 hHc5 hHd5 (by omega)
  · dsimp only [H] at hb5 hHc5 hHd5 hH_lb_b hH_lb_c hH_lb_d r_b r_c r_d
    exact u4_three_indep_sum hC6 hS hU_I hbU hcU hdU hbc hbd hcd hn_bc hn_cd hn_bd hb5 hHc5 hHd5 (by omega)

/-- Closure of ALL 4-vertex graphs `G[U]` when `eC₀ ≤ 1` (`C₀.card ≤ 2`, `eGU + ∑ ex ≤ 3`). -/
theorem u4_eC0_le1_d7 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hdeg7 : ∀ v : V, G.degree v ≤ 7) (hC6 : IsC6Free G) {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U C₀ I₀ : Finset V} (hU_C : Disjoint U C₀) (hU_I : Disjoint U I₀) (hC_I : Disjoint C₀ I₀)
    (hU4 : U.card = 4) (hC_le2 : C₀.card ≤ 2)
    (hC0_edge : ∀ y ∈ U, ∀ c₁ ∈ C₀, G.Adj y c₁ → ∃ c₂ ∈ C₀, c₁ ≠ c₂ ∧ (edgeInducedGraph G S hS.1).Adj c₁ c₂)
    {ex rxC₀ : V → ℕ}
    (hrx_le : ∀ x ∈ U, rxC₀ x ≤ (G.neighborFinset x ∩ C₀).card ∧
      rxC₀ x + ((G.neighborFinset x \ (edgeInducedGraph G S hS.1).neighborFinset x) ∩ I₀).card ≤ ex x)
    (h_acct : ∀ x ∈ U, ((edgeInducedGraph G S hS.1).neighborFinset x ∩ I₀).card +
      (G.neighborFinset x ∩ U).card + (G.neighborFinset x ∩ C₀).card + ex x = 7 + rxC₀ x)
    (h_sum : (G.induce (U : Set V)).edgeFinset.card + ∑ x ∈ U, ex x ≤ 3) : False := by
  let H := edgeInducedGraph G S hS.1
  have heGU_le3 : (G.induce (U : Set V)).edgeFinset.card ≤ 3 := by omega
  have hcx_le2 : ∀ x ∈ U, (G.neighborFinset x ∩ C₀).card ≤ 2 := fun x _ =>
    (Finset.card_le_card Finset.inter_subset_right).trans hC_le2
  have hg_fn : ∃ g : V → ℕ, (∀ x ∈ U, 7 ≤ (H.neighborFinset x ∩ I₀).card + g x) ∧
      (∀ x ∈ U, g x ≤ (G.neighborFinset x ∩ U).card + (G.neighborFinset x ∩ C₀).card + ex x) :=
    ⟨fun x => (G.neighborFinset x ∩ U).card + (G.neighborFinset x ∩ C₀).card + ex x,
      fun x hx => by have h1 := h_acct x hx; have h2 := (hrx_le x hx).1; dsimp only [H]; omega,
      fun _ _ => le_rfl⟩
  rcases classify_four_vert_le4 G hU4 (heGU_le3.trans (by decide)) with
    ⟨a, b, c, d, hU, hab, hac, had, hbc, hbd, hcd, hn_ab, hn_ac, hn_ad, hn_bc, hn_bd, hn_cd⟩ |
    ⟨a, b, c, d, hU, hab, hac, had, hbc, hbd, hcd, he_ab, hn_ac, hn_ad, hn_bc, hn_bd, hn_cd⟩ |
    ⟨a, b, c, d, hU, hab, hac, had, hbc, hbd, hcd, he_ab, he_cd, hn_ac, hn_ad, hn_bc, hn_bd⟩ |
    ⟨a, b, c, d, hU, hab, hac, had, hbc, hbd, hcd, he_ab, he_bc, hn_ac, hn_ad, hn_bd, hn_cd⟩ |
    ⟨a, b, c, d, hU, hab, hac, had, hbc, hbd, hcd, he_ab, he_bc, he_cd, hn_ac, hn_ad, hn_bd⟩ |
    ⟨a, b, c, d, hU, hab, hac, had, hbc, hbd, hcd, he_ab, he_ac, he_bc, hn_ad, hn_bd, hn_cd⟩ |
    ⟨a, b, c, d, hU, hab, hac, had, hbc, hbd, hcd, he_ab, he_ac, he_ad, hn_bc, hn_bd, hn_cd⟩ |
    ⟨a, b, c, d, hU, hab, hac, had, hbc, hbd, hcd, he_ab, he_bc, he_cd, he_ad, _, _⟩ |
    ⟨a, b, c, d, hU, hab, hac, had, hbc, hbd, hcd, he_ab, he_ac, he_bc, he_ad, _, _⟩
  · have hs : ex a + ex b + ex c + ex d ≤ 3 := by
      have h1 := h_sum; rw [sum_quad_eq_ld8 ex hU hab hac had hbc hbd hcd] at h1; omega
    exact u4_4k1_eC0_le1_d7 hdeg7 hC6 hS hU_C hU_I hC_I hC_le2 hC0_edge hU hab hac had hbc hbd hcd
      hn_ab hn_ac hn_ad hn_bc hn_bd hn_cd hrx_le h_acct hs
  · have he := quad_edge_formula_ld8 G hU hab hac had hbc hbd hcd
    rw [if_pos he_ab, if_neg hn_ac, if_neg hn_ad, if_neg hn_bc, if_neg hn_bd, if_neg hn_cd] at he
    have hs : ex a + ex b + ex c + ex d ≤ 2 := by
      have h1 := h_sum; rw [he, sum_quad_eq_ld8 ex hU hab hac had hbc hbd hcd] at h1; omega
    exact u4_k2_2k1_eC0_le1_d7 hdeg7 hC6 hS hU_C hU_I hC_I hC_le2 hC0_edge hU hab hac had hbc hbd hcd
      he_ab hn_ac hn_ad hn_bc hn_bd hn_cd hrx_le h_acct hs
  · have he := quad_edge_formula_ld8 G hU hab hac had hbc hbd hcd
    rw [if_pos he_ab, if_neg hn_ac, if_neg hn_ad, if_neg hn_bc, if_neg hn_bd, if_pos he_cd] at he
    have hs : ex a + ex b + ex c + ex d ≤ 1 := by
      have h1 := h_sum; rw [he, sum_quad_eq_ld8 ex hU hab hac had hbc hbd hcd] at h1; omega
    have h4 : ∀ u ∈ U, 4 - ex u ≤ (H.neighborFinset u ∩ I₀).card := fun u hu => by
      have h1 := h_acct u hu; have h2 := (hrx_le u hu).1; have h3 := hcx_le2 u hu
      have hdu : (G.neighborFinset u ∩ U).card = 1 := by
        rw [hU] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · rw [degIn_quad_a_d7 G hU hab hac had hbc hbd hcd, if_pos he_ab, if_neg hn_ac, if_neg hn_ad]
        · rw [degIn_quad_b_d7 G hU hab hac had hbc hbd hcd, if_pos he_ab, if_neg hn_bc, if_neg hn_bd]
        · rw [degIn_quad_c_d7 G hU hab hac had hbc hbd hcd, if_neg hn_ac, if_neg hn_bc, if_pos he_cd]
        · rw [degIn_quad_d_d7 G hU hab hac had hbc hbd hcd, if_neg hn_ad, if_neg hn_bd, if_pos he_cd]
      dsimp only [H] at h1 ⊢; omega
    exact u4_2k2_contra hC6 hS hU_I (hU ▸ by simp) (hU ▸ by simp) (hU ▸ by simp) (hU ▸ by simp)
      hab hac had hbc hbd hcd he_ab he_cd hn_ad hn_bc hs h4
  · have he := quad_edge_formula_ld8 G hU hab hac had hbc hbd hcd
    rw [if_pos he_ab, if_neg hn_ac, if_neg hn_ad, if_pos he_bc, if_neg hn_bd, if_neg hn_cd] at he
    have hs : ex a + ex b + ex c + ex d ≤ 1 := by
      have h1 := h_sum; rw [he, sum_quad_eq_ld8 ex hU hab hac had hbc hbd hcd] at h1; omega
    obtain ⟨g, hgN, hg_ub⟩ := hg_fn
    have haU : a ∈ U := hU ▸ by simp
    have hcU : c ∈ U := hU ▸ by simp
    have hdU : d ∈ U := hU ▸ by simp
    have hda : (G.neighborFinset a ∩ U).card = 1 := by rw [degIn_quad_a_d7 G hU hab hac had hbc hbd hcd, if_pos he_ab, if_neg hn_ac, if_neg hn_ad]
    have hdc : (G.neighborFinset c ∩ U).card = 1 := by rw [degIn_quad_c_d7 G hU hab hac had hbc hbd hcd, if_neg hn_ac, if_pos he_bc, if_neg hn_cd]
    have hdd : (G.neighborFinset d ∩ U).card = 0 := by rw [degIn_quad_d_d7 G hU hab hac had hbc hbd hcd, if_neg hn_ad, if_neg hn_bd, if_neg hn_cd]
    have hga := hg_ub a haU; have hgc := hg_ub c hcU; have hgd := hg_ub d hdU
    have := hcx_le2 a haU; have := hcx_le2 c hcU; have := hcx_le2 d hdU
    exact p3_plus_u_trigger hC6 hS hU_I hgN hdU haU (hU ▸ by simp) hcU had.symm hbd.symm hcd.symm hab hac hbc
      he_ab he_bc (fun z => hn_ad z.symm) (fun z => hn_cd z.symm) (by omega) (by omega)
  · have he := quad_edge_formula_ld8 G hU hab hac had hbc hbd hcd
    rw [if_pos he_ab, if_neg hn_ac, if_neg hn_ad, if_pos he_bc, if_neg hn_bd, if_pos he_cd] at he
    have hs : ex a + ex b + ex c + ex d = 0 := by
      have h1 := h_sum; rw [he, sum_quad_eq_ld8 ex hU hab hac had hbc hbd hcd] at h1; omega
    have hlb : ∀ x ∈ U, (H.neighborFinset x ∩ I₀).card + (G.neighborFinset x ∩ U).card ≥ 5 - ex x := by
      intro x hx; have h1 := h_acct x hx; have h2 := (hrx_le x hx).1; have h3 := hcx_le2 x hx; dsimp only [H] at h1 ⊢; omega
    have hda : (G.neighborFinset a ∩ U).card = 1 := by rw [degIn_quad_a_d7 G hU hab hac had hbc hbd hcd, if_pos he_ab, if_neg hn_ac, if_neg hn_ad]
    have hdb : (G.neighborFinset b ∩ U).card = 2 := by rw [degIn_quad_b_d7 G hU hab hac had hbc hbd hcd, if_pos he_ab, if_pos he_bc, if_neg hn_bd]
    have hdc : (G.neighborFinset c ∩ U).card = 2 := by rw [degIn_quad_c_d7 G hU hab hac had hbc hbd hcd, if_neg hn_ac, if_pos he_bc, if_pos he_cd]
    have hdd : (G.neighborFinset d ∩ U).card = 1 := by rw [degIn_quad_d_d7 G hU hab hac had hbc hbd hcd, if_neg hn_ad, if_neg hn_bd, if_pos he_cd]
    have l1 := hlb a (hU ▸ by simp); have l2 := hlb b (hU ▸ by simp)
    have l3 := hlb c (hU ▸ by simp); have l4 := hlb d (hU ▸ by simp)
    dsimp only [H] at l1 l2 l3 l4
    exact u4_p4_contra hC6 hS hU_I (hU ▸ by simp) (hU ▸ by simp) (hU ▸ by simp) (hU ▸ by simp)
      hab hac had hbc hbd hcd he_ab he_cd hn_ac hn_bd (by omega) (by omega) (by omega) (by omega)
  · have he := quad_edge_formula_ld8 G hU hab hac had hbc hbd hcd
    rw [if_pos he_ab, if_pos he_ac, if_neg hn_ad, if_pos he_bc, if_neg hn_bd, if_neg hn_cd] at he
    have hs : ex a + ex b + ex c + ex d = 0 := by
      have h1 := h_sum; rw [he, sum_quad_eq_ld8 ex hU hab hac had hbc hbd hcd] at h1; omega
    obtain ⟨g, hgN, hg_ub⟩ := hg_fn
    have hda : (G.neighborFinset a ∩ U).card = 2 := by rw [degIn_quad_a_d7 G hU hab hac had hbc hbd hcd, if_pos he_ab, if_pos he_ac, if_neg hn_ad]
    have hdb : (G.neighborFinset b ∩ U).card = 2 := by rw [degIn_quad_b_d7 G hU hab hac had hbc hbd hcd, if_pos he_ab, if_pos he_bc, if_neg hn_bd]
    have hdd : (G.neighborFinset d ∩ U).card = 0 := by rw [degIn_quad_d_d7 G hU hab hac had hbc hbd hcd, if_neg hn_ad, if_neg hn_bd, if_neg hn_cd]
    have hga := hg_ub a (hU ▸ by simp); have hgb := hg_ub b (hU ▸ by simp); have hgd := hg_ub d (hU ▸ by simp)
    have := hcx_le2 a (hU ▸ by simp); have := hcx_le2 b (hU ▸ by simp); have := hcx_le2 d (hU ▸ by simp)
    exact p3_plus_u_trigger hC6 hS hU_I hgN (hU ▸ by simp) (hU ▸ by simp) (hU ▸ by simp) (hU ▸ by simp)
      had.symm hcd.symm hbd.symm hac hab hbc.symm he_ac he_bc.symm (fun z => hn_ad z.symm) (fun z => hn_bd z.symm)
      (by omega) (by omega)
  · have he := quad_edge_formula_ld8 G hU hab hac had hbc hbd hcd
    rw [if_pos he_ab, if_pos he_ac, if_pos he_ad, if_neg hn_bc, if_neg hn_bd, if_neg hn_cd] at he
    have hs : ex a + ex b + ex c + ex d = 0 := by
      have h1 := h_sum; rw [he, sum_quad_eq_ld8 ex hU hab hac had hbc hbd hcd] at h1; omega
    obtain ⟨g, hgN, hg_ub⟩ := hg_fn
    have hdb : (G.neighborFinset b ∩ U).card = 1 := by rw [degIn_quad_b_d7 G hU hab hac had hbc hbd hcd, if_pos he_ab, if_neg hn_bc, if_neg hn_bd]
    have hdc : (G.neighborFinset c ∩ U).card = 1 := by rw [degIn_quad_c_d7 G hU hab hac had hbc hbd hcd, if_pos he_ac, if_neg hn_bc, if_neg hn_cd]
    have hdd : (G.neighborFinset d ∩ U).card = 1 := by rw [degIn_quad_d_d7 G hU hab hac had hbc hbd hcd, if_pos he_ad, if_neg hn_bd, if_neg hn_cd]
    have hgb := hg_ub b (hU ▸ by simp); have hgc := hg_ub c (hU ▸ by simp); have hgd := hg_ub d (hU ▸ by simp)
    have := hcx_le2 b (hU ▸ by simp); have := hcx_le2 c (hU ▸ by simp); have := hcx_le2 d (hU ▸ by simp)
    exact p3_plus_u_trigger hC6 hS hU_I hgN (hU ▸ by simp) (hU ▸ by simp) (hU ▸ by simp) (hU ▸ by simp)
      hbd.symm had.symm hcd.symm hab.symm hbc hac he_ab.symm he_ac (fun z => hn_bd z.symm) (fun z => hn_cd z.symm)
      (by omega) (by omega)
  · have he := quad_edge_formula_ld8 G hU hab hac had hbc hbd hcd
    rw [if_pos he_ab, if_pos he_bc, if_pos he_cd, if_pos he_ad] at he
    split_ifs at he; omega
  · have he := quad_edge_formula_ld8 G hU hab hac had hbc hbd hcd
    rw [if_pos he_ab, if_pos he_ac, if_pos he_bc, if_pos he_ad] at he
    split_ifs at he; omega

end LD7
