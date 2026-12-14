/-
  `LD7/CaseU4_P3_K2_Helpers_D7.lean`: Shared helper lemmas for `K₂ + 2K₁` inside `U4P3Ctx`
  (`k2_edge_pqc_c6`, `k2_indep_triple_disj_all_pos_contra`, and `|H| = 1` / `ex = 3` kills).
-/

import LD7.CaseU4_P3_Sparse

namespace LD7

open scoped Classical
open SimpleGraph CCKP43 LD3 LD8

lemma k2_edge_pqc_c6 {V : Type*} [Fintype V] {G : SimpleGraph V} (ctx : U4P3Ctx G)
    {u₁ u₂ v c₁ c₂ : V} (hu1 : u₁ ∈ ctx.U) (hu2 : u₂ ∈ ctx.U) (hv : v ∈ ctx.U)
    (h12 : u₁ ≠ u₂) (h1v : u₁ ≠ v) (h2v : u₂ ≠ v) (e12 : G.Adj u₁ u₂) (hn2v : ¬G.Adj u₂ v)
    (hc1 : c₁ ∈ ctx.C₀) (hc2 : c₂ ∈ ctx.C₀) (hc12 : c₁ ≠ c₂)
    (hc12H : (edgeInducedGraph G ctx.S ctx.hS.1).Adj c₁ c₂)
    (h1c1 : G.Adj u₁ c₁) (hvc2 : G.Adj v c₂)
    (h2_ge2 : 2 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset u₂ ∩ ctx.I₀).card)
    (hv_ge2 : 2 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset v ∩ ctx.I₀).card) : False := by
  have huI : ∀ u ∈ ctx.U, u ∉ ctx.I₀ := fun u hu h => Finset.disjoint_left.mp ctx.disj_UI hu h
  have hw1 : 1 ≤ (G.neighborFinset u₂ ∩ G.neighborFinset v ∩ ctx.I₀).card := by
    rcases inter_ge_of_nonadj_ld8 ctx.hC6 ctx.hS h2v hn2v (huI u₂ hu2) (huI v hv) with h | h <;> omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hw1
  have hw' := Finset.mem_inter.mp hw; have hw2v := Finset.mem_inter.mp hw'.1
  have hUC : ∀ u ∈ ctx.U, ∀ c ∈ ctx.C₀, u ≠ c := fun u hu c hc h => Finset.disjoint_left.mp ctx.hdisj_UC hu (h ▸ hc)
  have hUI : ∀ u ∈ ctx.U, ∀ x ∈ ctx.I₀, u ≠ x := fun u hu x hx h => Finset.disjoint_left.mp ctx.disj_UI hu (h ▸ hx)
  have hCI : ∀ c ∈ ctx.C₀, ∀ x ∈ ctx.I₀, c ≠ x := fun c hc x hx h => Finset.disjoint_left.mp ctx.disj_CI hc (h ▸ hx)
  have hHG := edgeInducedGraph_le G ctx.S ctx.hS.1
  exact false_of_six_cycle_ld8 ctx.hC6 u₁ c₁ c₂ v w u₂
    (hUC u₁ hu1 c₁ hc1) (hUC u₁ hu1 c₂ hc2) h1v (hUI u₁ hu1 w hw'.2) h12
    hc12 (hUC v hv c₁ hc1).symm (hCI c₁ hc1 w hw'.2) (hUC u₂ hu2 c₁ hc1).symm
    (hUC v hv c₂ hc2).symm (hCI c₂ hc2 w hw'.2) (hUC u₂ hu2 c₂ hc2).symm
    (hUI v hv w hw'.2) h2v.symm (hUI u₂ hu2 w hw'.2).symm
    h1c1 (hHG hc12H) hvc2.symm ((G.mem_neighborFinset v w).mp hw2v.2)
    ((G.mem_neighborFinset u₂ w).mp hw2v.1).symm e12.symm

lemma k2_indep_triple_c6_contra {V : Type*} [Fintype V] {G : SimpleGraph V} (ctx : U4P3Ctx G)
    {w c d : V} (hwU : w ∈ ctx.U) (hcU : c ∈ ctx.U) (hdU : d ∈ ctx.U)
    (hwc : w ≠ c) (hwd : w ≠ d) (hcd : c ≠ d) (hn_wd : ¬G.Adj w d)
    (hc_cx3 : (G.neighborFinset c ∩ ctx.C₀).card = 3)
    (hdq : G.Adj d ctx.q) (hwp_or_r : G.Adj w ctx.p ∨ G.Adj w ctx.r)
    (hHw2 : 2 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset w ∩ ctx.I₀).card)
    (hHd2 : 2 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset d ∩ ctx.I₀).card) : False := by
  have hcC := adj_all_C0_of_cx3_d7 ctx hc_cx3
  have huI : ∀ u ∈ ctx.U, u ∉ ctx.I₀ := fun u hu h => Finset.disjoint_left.mp ctx.disj_UI hu h
  have hz1 : 1 ≤ (G.neighborFinset w ∩ G.neighborFinset d ∩ ctx.I₀).card := by
    rcases inter_ge_of_nonadj_ld8 ctx.hC6 ctx.hS hwd hn_wd (huI w hwU) (huI d hdU) with h | h <;> omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hz1
  have hz' := Finset.mem_inter.mp hz; have hzwd := Finset.mem_inter.mp hz'.1
  have hUC : ∀ u ∈ ctx.U, ∀ x ∈ ctx.C₀, u ≠ x := fun u hu x hx h => Finset.disjoint_left.mp ctx.hdisj_UC hu (h ▸ hx)
  have hUI : ∀ u ∈ ctx.U, ∀ x ∈ ctx.I₀, u ≠ x := fun u hu x hx h => Finset.disjoint_left.mp ctx.disj_UI hu (h ▸ hx)
  have hCI : ∀ x ∈ ctx.C₀, ∀ y ∈ ctx.I₀, x ≠ y := fun x hx y hy h => Finset.disjoint_left.mp ctx.disj_CI hx (h ▸ hy)
  rcases hwp_or_r with hwp | hwr
  · exact false_of_six_cycle_ld8 ctx.hC6 w ctx.p c ctx.q d z
      (hUC w hwU ctx.p ctx.p_mem) hwc (hUC w hwU ctx.q ctx.q_mem) hwd (hUI w hwU z hz'.2)
      (hUC c hcU ctx.p ctx.p_mem).symm ctx.hpq (hUC d hdU ctx.p ctx.p_mem).symm (hCI ctx.p ctx.p_mem z hz'.2)
      (hUC c hcU ctx.q ctx.q_mem) hcd (hUI c hcU z hz'.2)
      (hUC d hdU ctx.q ctx.q_mem).symm (hCI ctx.q ctx.q_mem z hz'.2) (hUI d hdU z hz'.2)
      hwp (hcC ctx.p ctx.p_mem).symm (hcC ctx.q ctx.q_mem) hdq.symm
      ((G.mem_neighborFinset d z).mp hzwd.2) ((G.mem_neighborFinset w z).mp hzwd.1).symm
  · exact false_of_six_cycle_ld8 ctx.hC6 w ctx.r c ctx.q d z
      (hUC w hwU ctx.r ctx.r_mem) hwc (hUC w hwU ctx.q ctx.q_mem) hwd (hUI w hwU z hz'.2)
      (hUC c hcU ctx.r ctx.r_mem).symm ctx.hqr.symm (hUC d hdU ctx.r ctx.r_mem).symm (hCI ctx.r ctx.r_mem z hz'.2)
      (hUC c hcU ctx.q ctx.q_mem) hcd (hUI c hcU z hz'.2)
      (hUC d hdU ctx.q ctx.q_mem).symm (hCI ctx.q ctx.q_mem z hz'.2) (hUI d hdU z hz'.2)
      hwr (hcC ctx.r ctx.r_mem).symm (hcC ctx.q ctx.q_mem) hdq.symm
      ((G.mem_neighborFinset d z).mp hzwd.2) ((G.mem_neighborFinset w z).mp hzwd.1).symm

lemma k2_indep_triple_disj_all_pos_contra {V : Type*} [Fintype V] {G : SimpleGraph V} (ctx : U4P3Ctx G)
    {x₁ x₂ x₃ : V} (hx1 : x₁ ∈ ctx.U) (hx2 : x₂ ∈ ctx.U) (hx3 : x₃ ∈ ctx.U)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hn12 : ¬G.Adj x₁ x₂) (hn13 : ¬G.Adj x₁ x₃) (hn23 : ¬G.Adj x₂ x₃)
    (hH1 : 3 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset x₁ ∩ ctx.I₀).card)
    (hH2 : 3 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset x₂ ∩ ctx.I₀).card)
    (hH3 : 3 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset x₃ ∩ ctx.I₀).card)
    (hp1 : 1 ≤ (G.neighborFinset x₁ ∩ ctx.C₀).card)
    (hp2 : 1 ≤ (G.neighborFinset x₂ ∩ ctx.C₀).card)
    (hp3 : 1 ≤ (G.neighborFinset x₃ ∩ ctx.C₀).card) : False := by
  have d12 : ∀ y ∈ ctx.C₀, G.Adj x₁ y → ¬G.Adj x₂ y := fun y hy h1 h2 =>
    c0_pair_disjoint_nbrs_d7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI hx1 hx2 hx3 h12 h13 h23
      hn13 hn23 hy h1 h2 (by omega) hH2 hH3
  have d13 : ∀ y ∈ ctx.C₀, G.Adj x₁ y → ¬G.Adj x₃ y := fun y hy h1 h3 =>
    c0_pair_disjoint_nbrs_d7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI hx1 hx3 hx2 h13 h12 h23.symm
      hn12 (fun z => hn23 z.symm) hy h1 h3 (by omega) hH3 hH2
  have d23 : ∀ y ∈ ctx.C₀, G.Adj x₂ y → ¬G.Adj x₃ y := fun y hy h2 h3 =>
    c0_pair_disjoint_nbrs_d7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI hx2 hx3 hx1 h23 h12.symm h13.symm
      (fun z => hn12 z.symm) (fun z => hn13 z.symm) hy h2 h3 (by omega) hH3 hH1
  obtain ⟨c₁, hc1C, h1c1⟩ := exists_c0_nbr_of_cx_pos_d7 hp1
  obtain ⟨c₂, hc2C, h2c2⟩ := exists_c0_nbr_of_cx_pos_d7 hp2
  obtain ⟨c₃, hc3C, h3c3⟩ := exists_c0_nbr_of_cx_pos_d7 hp3
  have h12c : c₁ ≠ c₂ := fun h => d12 c₁ hc1C h1c1 (h ▸ h2c2)
  have h13c : c₁ ≠ c₃ := fun h => d13 c₁ hc1C h1c1 (h ▸ h3c3)
  have h23c : c₂ ≠ c₃ := fun h => d23 c₂ hc2C h2c2 (h ▸ h3c3)
  have huI : ∀ u ∈ ctx.U, u ∉ ctx.I₀ := fun u hu h => Finset.disjoint_left.mp ctx.disj_UI hu h
  have opp : ∀ {u v : V}, u ∈ ctx.U → v ∈ ctx.U → u ≠ v → ¬G.Adj u v →
      2 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset u ∩ ctx.I₀).card →
      2 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset v ∩ ctx.I₀).card →
      G.Adj u ctx.p → G.Adj v ctx.r → False := fun {u v} hu hv huv hnuv hu2 hv2 hup hvr => by
    have gz : 1 ≤ (G.neighborFinset u ∩ G.neighborFinset v ∩ ctx.I₀).card := by
      rcases inter_ge_of_nonadj_ld8 ctx.hC6 ctx.hS huv hnuv (huI u hu) (huI v hv) with h | h <;> omega
    exact u4_p3_pr_opposite_c6 ctx hu hv huv hup hvr gz
  rw [ctx.hC_eq] at hc1C hc2C hc3C
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc1C hc2C hc3C
  rcases hc1C with rfl | rfl | rfl <;> rcases hc2C with h2eq | h2eq | h2eq <;> rcases hc3C with h3eq | h3eq | h3eq
  all_goals first
    | exact absurd h2eq.symm h12c | exact absurd h3eq.symm h13c | exact absurd (h2eq.trans h3eq.symm) h23c
    | exact opp hx1 hx2 h12 hn12 (by omega) (by omega) h1c1 (h2eq ▸ h2c2)
    | exact opp hx1 hx3 h13 hn13 (by omega) (by omega) h1c1 (h3eq ▸ h3c3)
    | exact opp hx2 hx1 h12.symm (fun z => hn12 z.symm) (by omega) (by omega) (h2eq ▸ h2c2) h1c1
    | exact opp hx3 hx1 h13.symm (fun z => hn13 z.symm) (by omega) (by omega) (h3eq ▸ h3c3) h1c1
    | exact opp hx2 hx3 h23 hn23 (by omega) (by omega) (h2eq ▸ h2c2) (h3eq ▸ h3c3)
    | exact opp hx3 hx2 h23.symm (fun z => hn23 z.symm) (by omega) (by omega) (h3eq ▸ h3c3) (h2eq ▸ h2c2)

lemma k2_cxc3_ex0_rest_kill {V : Type*} [Fintype V] {G : SimpleGraph V} (ctx : U4P3Ctx G)
    {a b c d : V} (haU : a ∈ ctx.U) (hbU : b ∈ ctx.U) (hcU : c ∈ ctx.U) (hdU : d ∈ ctx.U)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hn_ad : ¬G.Adj a d) (hn_bd : ¬G.Adj b d)
    (hcx_c : (G.neighborFinset c ∩ ctx.C₀).card = 3)
    (hHa_lb : 6 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset a ∩ ctx.I₀).card + (G.neighborFinset a ∩ ctx.C₀).card)
    (hHb_lb : 6 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset b ∩ ctx.I₀).card + (G.neighborFinset b ∩ ctx.C₀).card)
    (hHd_lb : 7 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset d ∩ ctx.I₀).card + (G.neighborFinset d ∩ ctx.C₀).card) :
    False := by
  have hHa3 : 3 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset a ∩ ctx.I₀).card := by have := ctx.hcx_le a haU; omega
  have hHb3 : 3 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset b ∩ ctx.I₀).card := by have := ctx.hcx_le b hbU; omega
  have hHd4 : 4 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset d ∩ ctx.I₀).card := by have := ctx.hcx_le d hdU; omega
  have hcC := adj_all_C0_of_cx3_d7 ctx hcx_c
  have no0 : ∀ {x : V}, x ∈ ctx.U →
      6 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset x ∩ ctx.I₀).card + (G.neighborFinset x ∩ ctx.C₀).card →
      1 ≤ (G.neighborFinset x ∩ ctx.C₀).card := fun {x} hx hl => by
    by_contra h0; exact no_cx0_deg6_when_q_hit_d7 ctx hcU hx (hcC ctx.q ctx.q_mem) (by omega) (by omega)
  have hca1 := no0 haU hHa_lb; have hcb1 := no0 hbU hHb_lb; have hcd1 := no0 hdU (by omega)
  have dab : ∀ y ∈ ctx.C₀, G.Adj a y → ¬G.Adj b y := fun y hy h1 h2 =>
    c0_pair_disjoint_nbrs_d7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI haU hbU hdU hab had hbd
      hn_ad hn_bd hy h1 h2 (by omega) hHb3 (by omega)
  have huI : ∀ u ∈ ctx.U, u ∉ ctx.I₀ := fun u hu h => Finset.disjoint_left.mp ctx.disj_UI hu h
  have g1_ad : 1 ≤ (G.neighborFinset a ∩ G.neighborFinset d ∩ ctx.I₀).card := by
    rcases inter_ge_of_nonadj_ld8 ctx.hC6 ctx.hS had hn_ad (huI a haU) (huI d hdU) with h | h <;> omega
  have g1_da : 1 ≤ (G.neighborFinset d ∩ G.neighborFinset a ∩ ctx.I₀).card := by
    rcases inter_ge_of_nonadj_ld8 ctx.hC6 ctx.hS had.symm (fun z => hn_ad z.symm) (huI d hdU) (huI a haU) with h | h <;> omega
  have g1_bd : 1 ≤ (G.neighborFinset b ∩ G.neighborFinset d ∩ ctx.I₀).card := by
    rcases inter_ge_of_nonadj_ld8 ctx.hC6 ctx.hS hbd hn_bd (huI b hbU) (huI d hdU) with h | h <;> omega
  have g1_db : 1 ≤ (G.neighborFinset d ∩ G.neighborFinset b ∩ ctx.I₀).card := by
    rcases inter_ge_of_nonadj_ld8 ctx.hC6 ctx.hS hbd.symm (fun z => hn_bd z.symm) (huI d hdU) (huI b hbU) with h | h <;> omega
  obtain ⟨c_a, hcaC, hac_adj⟩ := exists_c0_nbr_of_cx_pos_d7 hca1
  obtain ⟨c_b, hcbC, hbc_adj⟩ := exists_c0_nbr_of_cx_pos_d7 hcb1
  obtain ⟨c_d, hcdC, hdc_adj⟩ := exists_c0_nbr_of_cx_pos_d7 hcd1
  have hab_n : c_a ≠ c_b := fun h => dab c_a hcaC hac_adj (h ▸ hbc_adj)
  rw [ctx.hC_eq] at hcaC hcbC hcdC
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcaC hcbC hcdC
  rcases hcdC with rfl | rfl | rfl <;> rcases hcaC with ha_eq | ha_eq | ha_eq <;> rcases hcbC with hb_eq | hb_eq | hb_eq
  all_goals first
    | exact absurd (ha_eq.trans hb_eq.symm) hab_n
    | exact k2_indep_triple_c6_contra ctx haU hcU hdU hac had hcd hn_ad hcx_c hdc_adj (Or.inl (ha_eq ▸ hac_adj)) (by omega) (by omega)
    | exact k2_indep_triple_c6_contra ctx haU hcU hdU hac had hcd hn_ad hcx_c hdc_adj (Or.inr (ha_eq ▸ hac_adj)) (by omega) (by omega)
    | exact k2_indep_triple_c6_contra ctx hbU hcU hdU hbc hbd hcd hn_bd hcx_c hdc_adj (Or.inl (hb_eq ▸ hbc_adj)) (by omega) (by omega)
    | exact k2_indep_triple_c6_contra ctx hbU hcU hdU hbc hbd hcd hn_bd hcx_c hdc_adj (Or.inr (hb_eq ▸ hbc_adj)) (by omega) (by omega)
    | exact u4_p3_pr_opposite_c6 ctx hdU haU had.symm hdc_adj (ha_eq ▸ hac_adj) g1_da
    | exact u4_p3_pr_opposite_c6 ctx hdU hbU hbd.symm hdc_adj (hb_eq ▸ hbc_adj) g1_db
    | exact u4_p3_pr_opposite_c6 ctx haU hdU had (ha_eq ▸ hac_adj) hdc_adj g1_ad
    | exact u4_p3_pr_opposite_c6 ctx hbU hdU hbd (hb_eq ▸ hbc_adj) hdc_adj g1_bd
    | exact k2_indep_triple_c6_contra ctx hdU hcU haU hcd.symm had.symm hac.symm (fun z => hn_ad z.symm) hcx_c (ha_eq ▸ hac_adj)
        (Or.inl hdc_adj) (by omega) (by omega)
    | exact k2_indep_triple_c6_contra ctx hdU hcU hbU hcd.symm hbd.symm hbc.symm (fun z => hn_bd z.symm) hcx_c (hb_eq ▸ hbc_adj)
        (Or.inl hdc_adj) (by omega) (by omega)
    | exact k2_indep_triple_c6_contra ctx hdU hcU haU hcd.symm had.symm hac.symm (fun z => hn_ad z.symm) hcx_c (ha_eq ▸ hac_adj)
        (Or.inr hdc_adj) (by omega) (by omega)
    | exact k2_indep_triple_c6_contra ctx hdU hcU hbU hcd.symm hbd.symm hbc.symm (fun z => hn_bd z.symm) hcx_c (hb_eq ▸ hbc_adj)
        (Or.inr hdc_adj) (by omega) (by omega)

lemma k2_ex_a3_kill {V : Type*} [Fintype V] {G : SimpleGraph V} (ctx : U4P3Ctx G)
    {a b c d : V} (_haU : a ∈ ctx.U) (hbU : b ∈ ctx.U) (hcU : c ∈ ctx.U) (hdU : d ∈ ctx.U)
    (_hab : a ≠ b) (_hac : a ≠ c) (_had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hn_bc : ¬G.Adj b c) (hn_bd : ¬G.Adj b d) (hn_cd : ¬G.Adj c d)
    (hHb_lb : 6 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset b ∩ ctx.I₀).card + (G.neighborFinset b ∩ ctx.C₀).card)
    (hHc_lb : 7 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset c ∩ ctx.I₀).card + (G.neighborFinset c ∩ ctx.C₀).card)
    (hHd_lb : 7 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset d ∩ ctx.I₀).card + (G.neighborFinset d ∩ ctx.C₀).card) :
    False := by
  have hHb3 : 3 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset b ∩ ctx.I₀).card := by have := ctx.hcx_le b hbU; omega
  have hHc4 : 4 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset c ∩ ctx.I₀).card := by have := ctx.hcx_le c hcU; omega
  have hHd4 : 4 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset d ∩ ctx.I₀).card := by have := ctx.hcx_le d hdU; omega
  have no3 : ∀ {x y z : V}, x ∈ ctx.U → y ∈ ctx.U → z ∈ ctx.U → x ≠ y → x ≠ z → y ≠ z →
      ¬G.Adj x y → ¬G.Adj x z → ¬G.Adj y z →
      3 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset x ∩ ctx.I₀).card →
      2 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset y ∩ ctx.I₀).card →
      2 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset z ∩ ctx.I₀).card →
      4 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset y ∩ ctx.I₀).card + (G.neighborFinset y ∩ ctx.C₀).card →
      4 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset z ∩ ctx.I₀).card + (G.neighborFinset z ∩ ctx.C₀).card →
      (G.neighborFinset x ∩ ctx.C₀).card = 3 → False :=
    fun hx hy hz hxy hxz hyz nxy nxz nyz hx3 hy2 hz2 ly lz hcx3 => by
      have ry := u4_p3_rule_P1 ctx hx hy hxy nxy hcx3 (by omega) hy2
      have rz := u4_p3_rule_P1 ctx hx hz hxz nxz hcx3 (by omega) hz2
      exact c0_pair_disjoint_nbrs_d7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI hy hz hx hyz hxy.symm hxz.symm
        (fun w => nxy w.symm) (fun w => nxz w.symm) ctx.q_mem ry.2 rz.2 (by have := ry.1; omega) (by have := rz.1; omega) hx3
  have hcb_le2 : (G.neighborFinset b ∩ ctx.C₀).card ≤ 2 := by
    by_contra hgt; exact no3 hbU hcU hdU hbc hbd hcd hn_bc hn_bd hn_cd hHb3 (by omega) (by omega) (by omega) (by omega)
      (by have := ctx.hcx_le b hbU; omega)
  have hcc_le2 : (G.neighborFinset c ∩ ctx.C₀).card ≤ 2 := by
    by_contra hgt; exact no3 hcU hbU hdU hbc.symm hcd hbd (fun z => hn_bc z.symm) hn_cd hn_bd (by omega) (by omega) (by omega) (by omega) (by omega)
      (by have := ctx.hcx_le c hcU; omega)
  have hcd_le2 : (G.neighborFinset d ∩ ctx.C₀).card ≤ 2 := by
    by_contra hgt; exact no3 hdU hbU hcU hbd.symm hcd.symm hbc (fun z => hn_bd z.symm) (fun z => hn_cd z.symm) hn_bc (by omega) (by omega) (by omega) (by omega) (by omega)
      (by have := ctx.hcx_le d hdU; omega)
  have hc1 : 1 ≤ (G.neighborFinset c ∩ ctx.C₀).card := by
    by_contra h0; have h := u4_p3_rule_P3 ctx hcU (by omega); omega
  have hd1 : 1 ≤ (G.neighborFinset d ∩ ctx.C₀).card := by
    by_contra h0; have h := u4_p3_rule_P3 ctx hdU (by omega); omega
  have hC0_edge : ∀ y ∈ ctx.U, ∀ c₁ ∈ ctx.C₀, G.Adj y c₁ →
      ∃ c₂ ∈ ctx.C₀, c₁ ≠ c₂ ∧ (edgeInducedGraph G ctx.S ctx.hS.1).Adj c₁ c₂ := fun _ _ c₁ hc1' _ => by
    rw [ctx.hC_eq] at hc1'; simp only [Finset.mem_insert, Finset.mem_singleton] at hc1'
    rcases hc1' with rfl | rfl | rfl
    · exact ⟨ctx.q, ctx.q_mem, ctx.hpq, ctx.hpqH⟩
    · exact ⟨ctx.p, ctx.p_mem, ctx.hpq.symm, ctx.hpqH.symm⟩
    · exact ⟨ctx.q, ctx.q_mem, ctx.hqr.symm, ctx.hqrH.symm⟩
  have hb1 : 1 ≤ (G.neighborFinset b ∩ ctx.C₀).card := by
    by_contra h0
    exact quad_cx0_kill_d7 ctx.hdeg7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI hC0_edge
      hbU hcU hbc hn_bc (by omega) (by omega) (by omega) hc1
  exact k2_indep_triple_disj_all_pos_contra ctx hbU hcU hdU hbc hbd hcd hn_bc hn_bd hn_cd
    (by omega) (by omega) (by omega) hb1 hc1 hd1

end LD7
