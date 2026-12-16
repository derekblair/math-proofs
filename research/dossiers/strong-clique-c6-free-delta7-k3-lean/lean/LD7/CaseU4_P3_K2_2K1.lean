/-
  `LD7/CaseU4_P3_K2_2K1.lean`: Barrier 5 (`U4P3Ctx`, `Δ = 7`, `H[C₀] ≅ P₃`) closure for
  `G[U] ≅ K₂ + 2K₁`.
-/

import LD7.CaseU4_P3_K2_Mid_D7

namespace LD7

open scoped Classical
open SimpleGraph CCKP43 LD3 LD8

private lemma k2_ab_nonH_sum_ex_le2 {V : Type*} [Fintype V] {G : SimpleGraph V} (ctx : U4P3Ctx G)
    {a b c d : V} (hU : ctx.U = {a, b, c, d}) (haU : a ∈ ctx.U) (hbU : b ∈ ctx.U)
    (hn_ac : ¬G.Adj a c) (hn_ad : ¬G.Adj a d) (hn_bc : ¬G.Adj b c)
    (hn_bd : ¬G.Adj b d) (hn_cd : ¬G.Adj c d)
    (hca0 : (G.neighborFinset a ∩ ctx.C₀).card = 0)
    (hcb0 : (G.neighborFinset b ∩ ctx.C₀).card = 0)
    (hm_sum : (1 - ((edgeInducedGraph G ctx.S ctx.hS.1).induce (ctx.U : Set V)).edgeFinset.card) +
      (ctx.ex a + ctx.ex b + ctx.ex c + ctx.ex d) ≤ 3) :
    ctx.ex a + ctx.ex b + ctx.ex c + ctx.ex d ≤ 2 := by
  let H := edgeInducedGraph G ctx.S ctx.hS.1
  have hab_nonH : ¬H.Adj a b := by
    intro habH
    have habS : s(a, b) ∈ ctx.S := (edgeInducedGraph_edgeFinset G ctx.S ctx.hS.1) ▸
      H.mem_edgeFinset.mpr (H.mem_edgeSet.mpr habH)
    have hpqS : s(ctx.p, ctx.q) ∈ ctx.S := (edgeInducedGraph_edgeFinset G ctx.S ctx.hS.1) ▸
      H.mem_edgeFinset.mpr (H.mem_edgeSet.mpr ctx.hpqH)
    obtain ⟨q₁, q₂, hq1, hq2, hq⟩ := ctx.hS.2 s(a, b) habS s(ctx.p, ctx.q) hpqS
    have hq1' : q₁ = a ∨ q₁ = b := by simpa only [Sym2.mem_iff] using hq1
    have hq2' : q₂ = ctx.p ∨ q₂ = ctx.q := by simpa only [Sym2.mem_iff] using hq2
    have noC0 : ∀ {u z : V}, u ∈ ctx.U → (G.neighborFinset u ∩ ctx.C₀).card = 0 →
        z ∈ ctx.C₀ → u ≠ z ∧ ¬G.Adj u z := fun {u z} hu hcx0 hzC =>
      ⟨fun h => Finset.disjoint_left.mp ctx.hdisj_UC hu (h ▸ hzC),
       fun hadj => by
         have hm : z ∈ G.neighborFinset u ∩ ctx.C₀ :=
           Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u z).mpr hadj, hzC⟩
         have := Finset.card_pos.mpr ⟨z, hm⟩; omega⟩
    rcases hq with heq | hadj <;> rcases hq1' with rfl | rfl <;> rcases hq2' with rfl | rfl
    all_goals first
      | exact (noC0 haU hca0 ctx.p_mem).1 heq | exact (noC0 haU hca0 ctx.q_mem).1 heq
      | exact (noC0 hbU hcb0 ctx.p_mem).1 heq | exact (noC0 hbU hcb0 ctx.q_mem).1 heq
      | exact (noC0 haU hca0 ctx.p_mem).2 hadj | exact (noC0 haU hca0 ctx.q_mem).2 hadj
      | exact (noC0 hbU hcb0 ctx.p_mem).2 hadj | exact (noC0 hbU hcb0 ctx.q_mem).2 hadj
  have hHU_empty : (H.induce (ctx.U : Set V)).edgeFinset = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv_H : H.Adj u.1 v.1 := (H.induce (ctx.U : Set V)).mem_edgeSet.mp
        ((H.induce (ctx.U : Set V)).mem_edgeFinset.mp he)
      have huv_G : G.Adj u.1 v.1 := edgeInducedGraph_le G ctx.S ctx.hS.1 huv_H
      rcases show u.1 = a ∨ u.1 = b ∨ u.1 = c ∨ u.1 = d by simpa [hU] using u.2 with
          h_ua | h_ub | h_uc | h_ud <;>
        rcases show v.1 = a ∨ v.1 = b ∨ v.1 = c ∨ v.1 = d by simpa [hU] using v.2 with
          h_va | h_vb | h_vc | h_vd
      all_goals first
        | exact G.loopless.irrefl _ (by rw [h_ua, h_va] at huv_G; exact huv_G)
        | exact G.loopless.irrefl _ (by rw [h_ub, h_vb] at huv_G; exact huv_G)
        | exact G.loopless.irrefl _ (by rw [h_uc, h_vc] at huv_G; exact huv_G)
        | exact G.loopless.irrefl _ (by rw [h_ud, h_vd] at huv_G; exact huv_G)
        | exact hab_nonH (by rw [h_ua, h_vb] at huv_H; exact huv_H)
        | exact hab_nonH (by rw [h_ub, h_va] at huv_H; exact huv_H.symm)
        | exact hn_ac (by rw [h_ua, h_vc] at huv_G; exact huv_G)
        | exact hn_ac (by rw [h_uc, h_va] at huv_G; exact huv_G.symm)
        | exact hn_ad (by rw [h_ua, h_vd] at huv_G; exact huv_G)
        | exact hn_ad (by rw [h_ud, h_va] at huv_G; exact huv_G.symm)
        | exact hn_bc (by rw [h_ub, h_vc] at huv_G; exact huv_G)
        | exact hn_bc (by rw [h_uc, h_vb] at huv_G; exact huv_G.symm)
        | exact hn_bd (by rw [h_ub, h_vd] at huv_G; exact huv_G)
        | exact hn_bd (by rw [h_ud, h_vb] at huv_G; exact huv_G.symm)
        | exact hn_cd (by rw [h_uc, h_vd] at huv_G; exact huv_G)
        | exact hn_cd (by rw [h_ud, h_vc] at huv_G; exact huv_G.symm)
  have hcard0 : (H.induce (ctx.U : Set V)).edgeFinset.card = 0 := by rw [hHU_empty]; simp
  dsimp only [H] at hcard0
  omega

/-- Closure of `G[U] ≅ K₂ + 2K₁` inside `U4P3Ctx` (`Δ = 7`). -/
theorem u4_p3_k2_2k1_d7 {V : Type*} [Fintype V] {G : SimpleGraph V} (ctx : U4P3Ctx G)
    {a b c d : V} (hU : ctx.U = {a, b, c, d})
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (he_ab : G.Adj a b) (hn_ac : ¬G.Adj a c) (hn_ad : ¬G.Adj a d)
    (hn_bc : ¬G.Adj b c) (hn_bd : ¬G.Adj b d) (hn_cd : ¬G.Adj c d) : False := by
  let H := edgeInducedGraph G ctx.S ctx.hS.1
  have haU : a ∈ ctx.U := hU ▸ by simp
  have hbU : b ∈ ctx.U := hU ▸ by simp
  have hcU : c ∈ ctx.U := hU ▸ by simp
  have hdU : d ∈ ctx.U := hU ▸ by simp
  have heGU : (G.induce (ctx.U : Set V)).edgeFinset.card = 1 := by
    have he := quad_edge_formula_ld8 G hU hab hac had hbc hbd hcd
    rw [if_pos he_ab, if_neg hn_ac, if_neg hn_ad, if_neg hn_bc, if_neg hn_bd, if_neg hn_cd] at he; omega
  have hm_sum : (1 - (H.induce (ctx.U : Set V)).edgeFinset.card) +
      (ctx.ex a + ctx.ex b + ctx.ex c + ctx.ex d) ≤ 3 := by
    have h1 := ctx.h_ex_sum; rw [heGU, sum_quad_eq_ld8 ctx.ex hU hab hac had hbc hbd hcd] at h1
    dsimp only [H] at h1 ⊢; omega
  have hes : ctx.ex a + ctx.ex b + ctx.ex c + ctx.ex d ≤ 3 := by omega
  have hda : (G.neighborFinset a ∩ ctx.U).card = 1 := by rw [degIn_quad_a_d7 G hU hab hac had hbc hbd hcd, if_pos he_ab, if_neg hn_ac, if_neg hn_ad]
  have hdb : (G.neighborFinset b ∩ ctx.U).card = 1 := by rw [degIn_quad_b_d7 G hU hab hac had hbc hbd hcd, if_pos he_ab, if_neg hn_bc, if_neg hn_bd]
  have hdc : (G.neighborFinset c ∩ ctx.U).card = 0 := by rw [degIn_quad_c_d7 G hU hab hac had hbc hbd hcd, if_neg hn_ac, if_neg hn_bc, if_neg hn_cd]
  have hdd : (G.neighborFinset d ∩ ctx.U).card = 0 := by rw [degIn_quad_d_d7 G hU hab hac had hbc hbd hcd, if_neg hn_ad, if_neg hn_bd, if_neg hn_cd]
  have hHa_lb : 6 ≤ (H.neighborFinset a ∩ ctx.I₀).card + (G.neighborFinset a ∩ ctx.C₀).card + ctx.ex a := by
    have h1 := ctx.h_acct a haU; have h2 := (ctx.hrx_le a haU).1; dsimp only [H] at h1 ⊢; omega
  have hHb_lb : 6 ≤ (H.neighborFinset b ∩ ctx.I₀).card + (G.neighborFinset b ∩ ctx.C₀).card + ctx.ex b := by
    have h1 := ctx.h_acct b hbU; have h2 := (ctx.hrx_le b hbU).1; dsimp only [H] at h1 ⊢; omega
  have hHc_lb : 7 ≤ (H.neighborFinset c ∩ ctx.I₀).card + (G.neighborFinset c ∩ ctx.C₀).card + ctx.ex c := by
    have h1 := ctx.h_acct c hcU; have h2 := (ctx.hrx_le c hcU).1; dsimp only [H] at h1 ⊢; omega
  have hHd_lb : 7 ≤ (H.neighborFinset d ∩ ctx.I₀).card + (G.neighborFinset d ∩ ctx.C₀).card + ctx.ex d := by
    have h1 := ctx.h_acct d hdU; have h2 := (ctx.hrx_le d hdU).1; dsimp only [H] at h1 ⊢; omega
  have hrxI : ∀ x ∈ ctx.U, ((G.neighborFinset x \ H.neighborFinset x) ∩ ctx.I₀).card ≤ ctx.ex x :=
    fun x hx => by have := (ctx.hrx_le x hx).2; dsimp only [H]; omega
  have hHc2 : 2 ≤ (H.neighborFinset c ∩ ctx.I₀).card := by
    by_contra hlt
    have hcx_c : (G.neighborFinset c ∩ ctx.C₀).card = 3 := by have := ctx.hcx_le c hcU; dsimp only [H] at hHc_lb hlt; omega
    dsimp only [H] at hHa_lb hHb_lb hHd_lb
    exact k2_cxc3_ex0_rest_kill ctx haU hbU hcU hdU hab hac had hbc hbd hcd hn_ad hn_bd hcx_c
      (by omega) (by omega) (by omega)
  have hHd2 : 2 ≤ (H.neighborFinset d ∩ ctx.I₀).card := by
    by_contra hlt
    have hcx_d : (G.neighborFinset d ∩ ctx.C₀).card = 3 := by have := ctx.hcx_le d hdU; dsimp only [H] at hHd_lb hlt; omega
    dsimp only [H] at hHa_lb hHb_lb hHc_lb
    exact k2_cxc3_ex0_rest_kill ctx haU hbU hdU hcU hab had hac hbd hbc hcd.symm hn_ac hn_bc hcx_d
      (by omega) (by omega) (by omega)
  have no_ex_edge3 : ∀ {u₁ u₂ : V}, u₁ ∈ ctx.U → u₂ ∈ ctx.U → u₁ ≠ u₂ → u₁ ≠ c → u₁ ≠ d → u₂ ≠ c → u₂ ≠ d →
      ¬G.Adj u₂ c → ¬G.Adj u₂ d →
      ctx.ex u₁ + ctx.ex u₂ + ctx.ex c + ctx.ex d ≤ 3 →
      6 ≤ (H.neighborFinset u₂ ∩ ctx.I₀).card + (G.neighborFinset u₂ ∩ ctx.C₀).card + ctx.ex u₂ →
      ctx.ex u₁ = 3 → False := fun hu1 hu2 h12 h1c h1d h2c h2d n2c n2d hes_u l2 hex3 => by
    dsimp only [H] at l2 hHc_lb hHd_lb
    exact k2_ex_a3_kill ctx hu1 hu2 hcU hdU h12 h1c h1d h2c h2d hcd n2c n2d hn_cd
      (by omega) (by omega) (by omega)
  have hex_a_le2 : ctx.ex a ≤ 2 := by
    by_contra hgt; exact no_ex_edge3 haU hbU hab hac had hbc hbd hn_bc hn_bd hes hHb_lb (by omega)
  have hex_b_le2 : ctx.ex b ≤ 2 := by
    by_contra hgt; exact no_ex_edge3 hbU haU hab.symm hbc hbd hac had hn_ac hn_ad (by omega) hHa_lb (by omega)
  have hHa2 : 2 ≤ (H.neighborFinset a ∩ ctx.I₀).card := by
    by_contra hlt
    have hca3 : (G.neighborFinset a ∩ ctx.C₀).card = 3 := by have := ctx.hcx_le a haU; dsimp only [H] at hHa_lb hlt; omega
    dsimp only [H] at hHa_lb hHb_lb hHc_lb hHd_lb hlt
    exact k2_cx_a3_ex_a2_kill ctx haU hbU hcU hdU hab hac had hbc hbd hcd hn_bc hn_bd hn_cd
      hca3 (by omega) (by omega) (by omega) (by omega)
      (by have := hrxI b hbU; dsimp only [H] at this; exact this)
      (by have := hrxI c hcU; dsimp only [H] at this; exact this)
      (by have := hrxI d hdU; dsimp only [H] at this; exact this)
  have hHb2 : 2 ≤ (H.neighborFinset b ∩ ctx.I₀).card := by
    by_contra hlt
    have hcb3 : (G.neighborFinset b ∩ ctx.C₀).card = 3 := by have := ctx.hcx_le b hbU; dsimp only [H] at hHb_lb hlt; omega
    dsimp only [H] at hHa_lb hHb_lb hHc_lb hHd_lb hlt
    exact k2_cx_a3_ex_a2_kill ctx hbU haU hcU hdU hab.symm hbc hbd hac had hcd hn_ac hn_ad hn_cd
      hcb3 (by omega) (by omega) (by omega) (by omega)
      (by have := hrxI a haU; dsimp only [H] at this; exact this)
      (by have := hrxI c hcU; dsimp only [H] at this; exact this)
      (by have := hrxI d hdU; dsimp only [H] at this; exact this)
  obtain ⟨hca_le2, hcb_le2, hcc_le2, hcd_le2⟩ :=
    k2_ge2_cx_le2 ctx haU hbU hcU hdU hab hac had hbc hbd hcd he_ab hn_ac hn_ad hn_bc hn_bd hn_cd hes
      (by dsimp only [H] at hHa_lb; exact hHa_lb) (by dsimp only [H] at hHb_lb; exact hHb_lb)
      (by dsimp only [H] at hHc_lb; exact hHc_lb) (by dsimp only [H] at hHd_lb; exact hHd_lb)
      (by dsimp only [H] at hHa2; exact hHa2) (by dsimp only [H] at hHb2; exact hHb2)
      (by dsimp only [H] at hHc2; exact hHc2) (by dsimp only [H] at hHd2; exact hHd2)
  have hex_c_le2 : ctx.ex c ≤ 2 := by
    by_contra hgt
    dsimp only [H] at hHa_lb hHb_lb hHc_lb hHd_lb
    exact k2_ex_c3_ge2_kill ctx haU hbU hcU hdU hab hac had hbc hbd hcd he_ab hn_ac hn_ad hn_bc hn_bd hn_cd
      hca_le2 hcb_le2 hcc_le2 hcd_le2 (by omega) (by omega) (by omega) hHc_lb (by omega)
  have hex_d_le2 : ctx.ex d ≤ 2 := by
    by_contra hgt
    dsimp only [H] at hHa_lb hHb_lb hHc_lb hHd_lb
    exact k2_ex_c3_ge2_kill ctx haU hbU hdU hcU hab had hac hbd hbc hcd.symm he_ab hn_ad hn_ac hn_bd hn_bc (fun z => hn_cd z.symm)
      hca_le2 hcb_le2 hcd_le2 hcc_le2 (by omega) (by omega) (by omega) hHd_lb (by omega)
  dsimp only [H] at hHa_lb hHb_lb hHc_lb hHd_lb hHa2 hHb2 hHc2 hHd2
  have hHc3 : 3 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset c ∩ ctx.I₀).card := by omega
  have hHd3 : 3 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset d ∩ ctx.I₀).card := by omega
  have hC_card : ctx.C₀.card ≤ 3 := by
    rw [ctx.hC_eq]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
  have hac_disj : ∀ y ∈ ctx.C₀, G.Adj a y → ¬G.Adj c y := fun y hy ha hc =>
    c0_pair_disjoint_nbrs_d7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI haU hcU hdU hac had hcd
      hn_ad hn_cd hy ha hc hHa2 hHc3 hHd3
  have had_disj : ∀ y ∈ ctx.C₀, G.Adj a y → ¬G.Adj d y := fun y hy ha hd =>
    c0_pair_disjoint_nbrs_d7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI haU hdU hcU had hac hcd.symm
      hn_ac (fun z => hn_cd z.symm) hy ha hd hHa2 hHd3 hHc3
  have hbc_disj : ∀ y ∈ ctx.C₀, G.Adj b y → ¬G.Adj c y := fun y hy hb hc =>
    c0_pair_disjoint_nbrs_d7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI hbU hcU hdU hbc hbd hcd
      hn_bd hn_cd hy hb hc hHb2 hHc3 hHd3
  have hbd_disj : ∀ y ∈ ctx.C₀, G.Adj b y → ¬G.Adj d y := fun y hy hb hd =>
    c0_pair_disjoint_nbrs_d7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI hbU hdU hcU hbd hbc hcd.symm
      hn_bc (fun z => hn_cd z.symm) hy hb hd hHb2 hHd3 hHc3
  have hab_disj : ∀ y ∈ ctx.C₀, G.Adj a y → ¬G.Adj b y := fun y hy ha hb => by
    by_cases h3a : 3 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset a ∩ ctx.I₀).card
    · exact c0_pair_disjoint_nbrs_d7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI hbU haU hcU hab.symm hbc hac
        hn_bc hn_ac hy hb ha hHb2 h3a hHc3
    · have h3b : 3 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset b ∩ ctx.I₀).card := by omega
      exact c0_pair_disjoint_nbrs_d7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI haU hbU hcU hab hac hbc
        hn_ac hn_bc hy ha hb hHa2 h3b hHc3
  have hcd_disj : ∀ y ∈ ctx.C₀, G.Adj c y → ¬G.Adj d y := fun y hy hc hd => by
    by_cases h3a : 3 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset a ∩ ctx.I₀).card
    · exact c0_pair_disjoint_nbrs_d7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI hcU hdU haU hcd hac.symm had.symm
        (fun z => hn_ac z.symm) (fun z => hn_ad z.symm) hy hc hd (by omega) hHd3 h3a
    · have h3b : 3 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset b ∩ ctx.I₀).card := by omega
      exact c0_pair_disjoint_nbrs_d7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI hcU hdU hbU hcd hbc.symm hbd.symm
        (fun z => hn_bc z.symm) (fun z => hn_bd z.symm) hy hc hd (by omega) hHd3 h3b
  have hcx_sum3 : (G.neighborFinset a ∩ ctx.C₀).card + (G.neighborFinset b ∩ ctx.C₀).card +
      (G.neighborFinset c ∩ ctx.C₀).card + (G.neighborFinset d ∩ ctx.C₀).card ≤ 3 := by
    have hdisj : ∀ {u v : V}, (∀ y ∈ ctx.C₀, G.Adj u y → ¬G.Adj v y) →
        Disjoint (G.neighborFinset u ∩ ctx.C₀) (G.neighborFinset v ∩ ctx.C₀) := fun {u v} hp =>
      Finset.disjoint_left.mpr fun w hwu hwv => hp w (Finset.mem_inter.mp hwu).2
        ((G.mem_neighborFinset u w).mp (Finset.mem_inter.mp hwu).1)
        ((G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hwv).1)
    have hsub : (G.neighborFinset a ∩ ctx.C₀) ∪ (G.neighborFinset b ∩ ctx.C₀) ∪
        (G.neighborFinset c ∩ ctx.C₀) ∪ (G.neighborFinset d ∩ ctx.C₀) ⊆ ctx.C₀ := fun w hw => by
      rcases Finset.mem_union.mp hw with h1 | hwd
      · rcases Finset.mem_union.mp h1 with h2 | hwc
        · rcases Finset.mem_union.mp h2 with hwa | hwb
          · exact (Finset.mem_inter.mp hwa).2
          · exact (Finset.mem_inter.mp hwb).2
        · exact (Finset.mem_inter.mp hwc).2
      · exact (Finset.mem_inter.mp hwd).2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨hdisj had_disj, hdisj hbd_disj⟩, hdisj hcd_disj⟩),
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj hac_disj, hdisj hbc_disj⟩),
        Finset.card_union_of_disjoint (hdisj hab_disj)] at hle
    exact hle.trans hC_card
  have hC0_edge : ∀ y ∈ ctx.U, ∀ c₁ ∈ ctx.C₀, G.Adj y c₁ →
      ∃ c₂ ∈ ctx.C₀, c₁ ≠ c₂ ∧ (edgeInducedGraph G ctx.S ctx.hS.1).Adj c₁ c₂ := fun _ _ c₁ hc1' _ => by
    rw [ctx.hC_eq] at hc1'; simp only [Finset.mem_insert, Finset.mem_singleton] at hc1'
    rcases hc1' with rfl | rfl | rfl
    · exact ⟨ctx.q, ctx.q_mem, ctx.hpq, ctx.hpqH⟩
    · exact ⟨ctx.p, ctx.p_mem, ctx.hpq.symm, ctx.hpqH.symm⟩
    · exact ⟨ctx.q, ctx.q_mem, ctx.hqr.symm, ctx.hqrH.symm⟩
  have kill_iso_cx_pos : ∀ {x y : V}, x ∈ ctx.U → y ∈ ctx.U → x ≠ a → x ≠ b → x ≠ y →
      y ≠ a → y ≠ b → ¬G.Adj x a → ¬G.Adj x b → ¬G.Adj x y → ¬G.Adj y a → ¬G.Adj y b →
      (G.neighborFinset x ∩ ctx.C₀).card ≤ 2 → (G.neighborFinset y ∩ ctx.C₀).card ≤ 2 →
      3 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset x ∩ ctx.I₀).card →
      3 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset y ∩ ctx.I₀).card →
      7 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset x ∩ ctx.I₀).card + (G.neighborFinset x ∩ ctx.C₀).card + ctx.ex x →
      7 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset y ∩ ctx.I₀).card + (G.neighborFinset y ∩ ctx.C₀).card + ctx.ex y →
      (∀ c₀ ∈ ctx.C₀, G.Adj a c₀ → ¬G.Adj x c₀) →
      (∀ c₀ ∈ ctx.C₀, G.Adj b c₀ → ¬G.Adj x c₀) →
      ((G.neighborFinset a ∩ ctx.C₀).card = 0 → (G.neighborFinset b ∩ ctx.C₀).card = 0 →
        ctx.ex a + ctx.ex b + ctx.ex x + ctx.ex y ≤ 2) →
      (G.neighborFinset x ∩ ctx.C₀).card + (G.neighborFinset y ∩ ctx.C₀).card ≤ 3 →
      1 ≤ (G.neighborFinset x ∩ ctx.C₀).card → False :=
    fun {x y} hxU hyU hxa hxb hxy hya hyb nxa nxb nxy nya nyb hx_le2 hy_le2 hHx3 _hHy3 lx ly dax dbx hex2 hcxy_sum hx1 => by
      have huI : ∀ w ∈ ctx.U, w ∉ ctx.I₀ := fun w hw h => Finset.disjoint_left.mp ctx.disj_UI hw h
      have no_edge_nbr : ∀ {u v : V}, u ∈ ctx.U → v ∈ ctx.U → u ≠ v → u ≠ x → v ≠ x → G.Adj u v →
          ¬G.Adj u x → ¬G.Adj v x →
          2 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset u ∩ ctx.I₀).card →
          2 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset v ∩ ctx.I₀).card →
          (∀ c₀ ∈ ctx.C₀, G.Adj u c₀ → ¬G.Adj x c₀) →
          1 ≤ (G.neighborFinset u ∩ ctx.C₀).card → False := fun {u v} hu hv huv hux hvx euv nux nvx hu2 hv2 dux hu1 => by
        obtain ⟨cu, hcuC, huu⟩ := exists_c0_nbr_of_cx_pos_d7 hu1
        obtain ⟨cx', hcxC, hxx⟩ := exists_c0_nbr_of_cx_pos_d7 hx1
        have hucx : cu ≠ cx' := fun h => dux cu hcuC huu (h ▸ hxx)
        have gxu : 1 ≤ (G.neighborFinset x ∩ G.neighborFinset u ∩ ctx.I₀).card := by
          rcases inter_ge_of_nonadj_ld8 ctx.hC6 ctx.hS hux.symm (fun z => nux z.symm) (huI x hxU) (huI u hu) with h | h <;> omega
        have gux : 1 ≤ (G.neighborFinset u ∩ G.neighborFinset x ∩ ctx.I₀).card := by
          rcases inter_ge_of_nonadj_ld8 ctx.hC6 ctx.hS hux nux (huI u hu) (huI x hxU) with h | h <;> omega
        rw [ctx.hC_eq] at hcuC hcxC; simp only [Finset.mem_insert, Finset.mem_singleton] at hcuC hcxC
        rcases hcuC with rfl | rfl | rfl <;> rcases hcxC with hx_eq | hx_eq | hx_eq
        all_goals first
          | exact absurd hx_eq.symm hucx
          | exact k2_edge_pqc_c6 ctx hu hv hxU huv hux hvx euv nvx ctx.p_mem ctx.q_mem ctx.hpq ctx.hpqH
              huu (hx_eq ▸ hxx) hv2 (by omega)
          | exact k2_edge_pqc_c6 ctx hu hv hxU huv hux hvx euv nvx ctx.r_mem ctx.q_mem ctx.hqr.symm ctx.hqrH.symm
              huu (hx_eq ▸ hxx) hv2 (by omega)
          | exact k2_edge_pqc_c6 ctx hu hv hxU huv hux hvx euv nvx ctx.q_mem ctx.p_mem ctx.hpq.symm ctx.hpqH.symm
              huu (hx_eq ▸ hxx) hv2 (by omega)
          | exact k2_edge_pqc_c6 ctx hu hv hxU huv hux hvx euv nvx ctx.q_mem ctx.r_mem ctx.hqr ctx.hqrH
              huu (hx_eq ▸ hxx) hv2 (by omega)
          | exact u4_p3_pr_opposite_c6 ctx hu hxU hux huu (hx_eq ▸ hxx) gux
          | exact u4_p3_pr_opposite_c6 ctx hxU hu hux.symm (hx_eq ▸ hxx) huu gxu
      have hca0 : (G.neighborFinset a ∩ ctx.C₀).card = 0 := by
        by_contra hpos
        exact no_edge_nbr haU hbU hab hxa.symm hxb.symm he_ab (fun z => nxa z.symm) (fun z => nxb z.symm)
          hHa2 hHb2 dax (by omega)
      have hcb0 : (G.neighborFinset b ∩ ctx.C₀).card = 0 := by
        by_contra hpos
        exact no_edge_nbr hbU haU hab.symm hxb.symm hxa.symm he_ab.symm (fun z => nxb z.symm) (fun z => nxa z.symm)
          hHb2 hHa2 dbx (by omega)
      have hes2 := hex2 hca0 hcb0
      have hea1 : 1 ≤ ctx.ex a := by
        by_contra h0
        exact quad_cx0_kill_d7 ctx.hdeg7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI hC0_edge
          haU hxU hxa.symm (fun z => nxa z.symm) hca0 (by omega) hHx3 hx1
      have heb1 : 1 ≤ ctx.ex b := by
        by_contra h0
        exact quad_cx0_kill_d7 ctx.hdeg7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI hC0_edge
          hbU hxU hxb.symm (fun z => nxb z.symm) hcb0 (by omega) hHx3 hx1
      have hrxa : _ ≤ ctx.ex a := (ctx.hrx_le a haU).2
      have hrxx : _ ≤ ctx.ex x := (ctx.hrx_le x hxU).2
      have hrxy : _ ≤ ctx.ex y := (ctx.hrx_le y hyU).2
      exact u4_three_indep_sum ctx.hC6 ctx.hS ctx.disj_UI haU hxU hyU hxa.symm hya.symm hxy
        (fun z => nxa z.symm) nxy (fun z => nya z.symm)
        (by omega) (by omega) (by omega) (by omega)
  have hcc0 : (G.neighborFinset c ∩ ctx.C₀).card = 0 := by
    by_contra hpos
    exact kill_iso_cx_pos hcU hdU hac.symm hbc.symm hcd had.symm hbd.symm
      (fun z => hn_ac z.symm) (fun z => hn_bc z.symm) hn_cd (fun z => hn_ad z.symm) (fun z => hn_bd z.symm)
      hcc_le2 hcd_le2 hHc3 hHd3 hHc_lb hHd_lb hac_disj hbc_disj
      (fun ha0 hb0 => k2_ab_nonH_sum_ex_le2 ctx hU haU hbU hn_ac hn_ad hn_bc hn_bd hn_cd ha0 hb0 hm_sum)
      (by omega) (by omega)
  have hcd0 : (G.neighborFinset d ∩ ctx.C₀).card = 0 := by
    by_contra hpos
    exact kill_iso_cx_pos hdU hcU had.symm hbd.symm hcd.symm hac.symm hbc.symm
      (fun z => hn_ad z.symm) (fun z => hn_bd z.symm) (fun z => hn_cd z.symm) (fun z => hn_ac z.symm) (fun z => hn_bc z.symm)
      hcd_le2 hcc_le2 hHd3 hHc3 hHd_lb hHc_lb had_disj hbd_disj
      (fun ha0 hb0 => by have := k2_ab_nonH_sum_ex_le2 ctx hU haU hbU hn_ac hn_ad hn_bc hn_bd hn_cd ha0 hb0 hm_sum; omega)
      (by omega) (by omega)
  have hp3_c := u4_p3_rule_P3 ctx hcU hcc0
  have hp3_d := u4_p3_rule_P3 ctx hdU hcd0
  have hex_c1 : 1 ≤ ctx.ex c := by omega
  have hex_d1 : 1 ≤ ctx.ex d := by omega
  have hca0 : (G.neighborFinset a ∩ ctx.C₀).card = 0 := by
    by_contra hpos
    by_cases hec1 : ctx.ex c = 1
    · exact quad_cx0_kill_d7 ctx.hdeg7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI hC0_edge
        hcU haU hac.symm (fun z => hn_ac z.symm) hcc0 (by omega) (by omega) (by omega)
    · exact quad_cx0_kill_d7 ctx.hdeg7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI hC0_edge
        hdU haU had.symm (fun z => hn_ad z.symm) hcd0 (by omega) (by omega) (by omega)
  have hcb0 : (G.neighborFinset b ∩ ctx.C₀).card = 0 := by
    by_contra hpos
    by_cases hec1 : ctx.ex c = 1
    · exact quad_cx0_kill_d7 ctx.hdeg7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI hC0_edge
        hcU hbU hbc.symm (fun z => hn_bc z.symm) hcc0 (by omega) (by omega) (by omega)
    · exact quad_cx0_kill_d7 ctx.hdeg7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI hC0_edge
        hdU hbU hbd.symm (fun z => hn_bd z.symm) hcd0 (by omega) (by omega) (by omega)
  have hes2 := k2_ab_nonH_sum_ex_le2 ctx hU haU hbU hn_ac hn_ad hn_bc hn_bd hn_cd hca0 hcb0 hm_sum
  have hrxa : _ ≤ ctx.ex a := (ctx.hrx_le a haU).2
  have hrxc : _ ≤ ctx.ex c := (ctx.hrx_le c hcU).2
  have hrxd : _ ≤ ctx.ex d := (ctx.hrx_le d hdU).2
  exact u4_three_indep_sum ctx.hC6 ctx.hS ctx.disj_UI haU hcU hdU hac had hcd hn_ac hn_cd hn_ad
    (by omega) (by omega) (by omega) (by omega)

end LD7