/-
  `LD7/CaseU4_P3_Sparse.lean`: Barrier 5 (`U4P3Ctx`, `Δ = 7`, `H[C₀] ≅ P₃`) closures for
  `2K₂`, `P₃ + K₁`, and `P₄`, plus shared `C₆` helpers (`u4_p3_pr_opposite_c6`,
  `u4_p4_diag23_contra`, `u4_p3_p4_adj3_c6`).
-/

import LD7.CaseU4_Helpers_D7
import LD7.CaseU4_Classify

namespace LD7

open scoped Classical
open SimpleGraph CCKP43 LD3 LD8

/-- Closure of `G[U] ≅ 2K₂` inside `U4P3Ctx` (`Δ = 7`). -/
theorem u4_p3_2k2_d7 {V : Type*} [Fintype V] {G : SimpleGraph V} (ctx : U4P3Ctx G)
    {a b c d : V} (hU : ctx.U = {a, b, c, d})
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (he_ab : G.Adj a b) (he_cd : G.Adj c d)
    (hn_ac : ¬G.Adj a c) (hn_ad : ¬G.Adj a d) (hn_bc : ¬G.Adj b c) (hn_bd : ¬G.Adj b d) : False := by
  let H := edgeInducedGraph G ctx.S ctx.hS.1
  have haU : a ∈ ctx.U := hU ▸ by simp
  have hbU : b ∈ ctx.U := hU ▸ by simp
  have hcU : c ∈ ctx.U := hU ▸ by simp
  have hdU : d ∈ ctx.U := hU ▸ by simp
  have heGU : (G.induce (ctx.U : Set V)).edgeFinset.card = 2 := by
    have he := quad_edge_formula_ld8 G hU hab hac had hbc hbd hcd
    rw [if_pos he_ab, if_neg hn_ac, if_neg hn_ad, if_neg hn_bc, if_neg hn_bd, if_pos he_cd] at he; omega
  have hes : ctx.ex a + ctx.ex b + ctx.ex c + ctx.ex d ≤ 2 := by
    have h1 := ctx.h_ex_sum; rw [heGU, sum_quad_eq_ld8 ctx.ex hU hab hac had hbc hbd hcd] at h1; omega
  have hdx : ∀ u ∈ ctx.U, (G.neighborFinset u ∩ ctx.U).card = 1 := fun u hu => by
    rw [hU] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · rw [degIn_quad_a_d7 G hU hab hac had hbc hbd hcd, if_pos he_ab, if_neg hn_ac, if_neg hn_ad]
    · rw [degIn_quad_b_d7 G hU hab hac had hbc hbd hcd, if_pos he_ab, if_neg hn_bc, if_neg hn_bd]
    · rw [degIn_quad_c_d7 G hU hab hac had hbc hbd hcd, if_neg hn_ac, if_neg hn_bc, if_pos he_cd]
    · rw [degIn_quad_d_d7 G hU hab hac had hbc hbd hcd, if_neg hn_ad, if_neg hn_bd, if_pos he_cd]
  have hH_lb : ∀ u ∈ ctx.U, 6 ≤ (H.neighborFinset u ∩ ctx.I₀).card +
      (G.neighborFinset u ∩ ctx.C₀).card + ctx.ex u := fun u hu => by
    have h1 := ctx.h_acct u hu; have h2 := hdx u hu; have h3 := (ctx.hrx_le u hu).1; dsimp only [H] at h1 ⊢; omega
  have kill_cx3_end : ∀ {u₁ u₂ v₁ v₂ : V}, u₁ ∈ ctx.U → u₂ ∈ ctx.U → v₁ ∈ ctx.U → v₂ ∈ ctx.U →
      u₁ ≠ u₂ → u₁ ≠ v₁ → u₁ ≠ v₂ → u₂ ≠ v₁ → u₂ ≠ v₂ → v₁ ≠ v₂ →
      G.Adj u₁ u₂ → G.Adj v₁ v₂ → ¬G.Adj u₂ v₁ →
      (G.neighborFinset u₁ ∩ ctx.C₀).card = 3 →
      2 ≤ (H.neighborFinset u₂ ∩ ctx.I₀).card → 3 ≤ (H.neighborFinset v₁ ∩ ctx.I₀).card →
      ctx.ex v₂ = 0 → False :=
    fun {u₁ u₂ v₁ v₂} hu1 hu2 hv1 hv2 h12 h1v1 h1v2 h2v1 h2v2 hv12 e12 ev12 n2v1 hcx1 h2 h3 hev2 => by
      have h1C := adj_all_C0_of_cx3_d7 ctx hcx1
      have hv2_cx1 : 1 ≤ (G.neighborFinset v₂ ∩ ctx.C₀).card := by
        by_contra h0
        have hv2_6 : 6 ≤ (H.neighborFinset v₂ ∩ ctx.I₀).card := by
          have := hH_lb v₂ hv2; dsimp only [H] at this ⊢; omega
        exact no_cx0_deg6_when_q_hit_d7 ctx hu1 hv2 (h1C ctx.q ctx.q_mem) (by omega)
          (by dsimp only [H] at hv2_6; exact hv2_6)
      obtain ⟨c₀, hc0C, hvc0⟩ := exists_c0_nbr_of_cx_pos_d7 hv2_cx1
      have huI : ∀ u ∈ ctx.U, u ∉ ctx.I₀ := fun u hu h => Finset.disjoint_left.mp ctx.disj_UI hu h
      have hz1 : 1 ≤ (G.neighborFinset u₂ ∩ G.neighborFinset v₁ ∩ ctx.I₀).card := by
        dsimp only [H] at h2 h3
        rcases inter_ge_of_nonadj_ld8 ctx.hC6 ctx.hS h2v1 n2v1 (huI u₂ hu2) (huI v₁ hv1) with h | h <;> omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hz1
      have hz' := Finset.mem_inter.mp hz; have hz21 := Finset.mem_inter.mp hz'.1
      have hUC : ∀ u ∈ ctx.U, ∀ c ∈ ctx.C₀, u ≠ c := fun u hu c hc h => Finset.disjoint_left.mp ctx.hdisj_UC hu (h ▸ hc)
      have hUI : ∀ u ∈ ctx.U, ∀ w ∈ ctx.I₀, u ≠ w := fun u hu w hw h => Finset.disjoint_left.mp ctx.disj_UI hu (h ▸ hw)
      have hCI : ∀ c ∈ ctx.C₀, ∀ w ∈ ctx.I₀, c ≠ w := fun c hc w hw h => Finset.disjoint_left.mp ctx.disj_CI hc (h ▸ hw)
      exact false_of_six_cycle_ld8 ctx.hC6 u₁ u₂ z v₁ v₂ c₀
        h12 (hUI u₁ hu1 z hz'.2) h1v1 h1v2 (hUC u₁ hu1 c₀ hc0C)
        (hUI u₂ hu2 z hz'.2) h2v1 h2v2 (hUC u₂ hu2 c₀ hc0C)
        (hUI v₁ hv1 z hz'.2).symm (hUI v₂ hv2 z hz'.2).symm
        (hCI c₀ hc0C z hz'.2).symm
        hv12 (hUC v₁ hv1 c₀ hc0C) (hUC v₂ hv2 c₀ hc0C)
        e12 ((G.mem_neighborFinset u₂ z).mp hz21.1) ((G.mem_neighborFinset v₁ z).mp hz21.2).symm
        ev12 hvc0 (h1C c₀ hc0C).symm
  have h_pair_ok : (2 ≤ (H.neighborFinset a ∩ ctx.I₀).card ∧ 2 ≤ (H.neighborFinset b ∩ ctx.I₀).card ∧
        (3 ≤ (H.neighborFinset a ∩ ctx.I₀).card ∨ 3 ≤ (H.neighborFinset b ∩ ctx.I₀).card)) ∧
      (2 ≤ (H.neighborFinset c ∩ ctx.I₀).card ∧ 2 ≤ (H.neighborFinset d ∩ ctx.I₀).card ∧
        (3 ≤ (H.neighborFinset c ∩ ctx.I₀).card ∨ 3 ≤ (H.neighborFinset d ∩ ctx.I₀).card)) := by
    have edge_ok : ∀ {u₁ u₂ v₁ v₂ : V}, u₁ ∈ ctx.U → u₂ ∈ ctx.U → v₁ ∈ ctx.U → v₂ ∈ ctx.U →
        u₁ ≠ u₂ → u₁ ≠ v₁ → u₁ ≠ v₂ → u₂ ≠ v₁ → u₂ ≠ v₂ → v₁ ≠ v₂ →
        G.Adj u₁ u₂ → G.Adj v₁ v₂ → ¬G.Adj u₁ v₁ → ¬G.Adj u₁ v₂ → ¬G.Adj u₂ v₁ → ¬G.Adj u₂ v₂ →
        ctx.ex u₁ + ctx.ex u₂ + ctx.ex v₁ + ctx.ex v₂ ≤ 2 →
        2 ≤ (H.neighborFinset u₁ ∩ ctx.I₀).card ∧ 2 ≤ (H.neighborFinset u₂ ∩ ctx.I₀).card ∧
          (3 ≤ (H.neighborFinset u₁ ∩ ctx.I₀).card ∨ 3 ≤ (H.neighborFinset u₂ ∩ ctx.I₀).card) := by
      intro u₁ u₂ v₁ v₂ hu1 hu2 hv1 hv2 h12 h1v1 h1v2 h2v1 h2v2 hv12 e12 ev12 n1v1 n1v2 n2v1 n2v2 hes'
      by_contra hbad
      have hv_ok : ∀ w ∈ ({v₁, v₂} : Finset V), w ∈ ctx.U → ctx.ex w = 0 →
          3 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset w ∩ ctx.I₀).card := fun w _ hw hew => by
        have hlw := hH_lb w hw; have hcw := ctx.hcx_le w hw; dsimp only [H] at hlw; omega
      have c1 := ctx.hcx_le u₁ hu1; have c2 := ctx.hcx_le u₂ hu2
      have l1 := hH_lb u₁ hu1; have l2 := hH_lb u₂ hu2
      dsimp only [H] at hbad l1 l2 ⊢
      by_cases h1 : ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset u₁ ∩ ctx.I₀).card ≤ 1
      · have hex1_2 : ctx.ex u₁ = 2 := by omega
        have hcx1 : (G.neighborFinset u₁ ∩ ctx.C₀).card = 3 := by omega
        have h2' : 2 ≤ (H.neighborFinset u₂ ∩ ctx.I₀).card := by dsimp only [H]; omega
        have h3' : 3 ≤ (H.neighborFinset v₁ ∩ ctx.I₀).card := hv_ok v₁ (by simp) hv1 (by omega)
        exact kill_cx3_end hu1 hu2 hv1 hv2 h12 h1v1 h1v2 h2v1 h2v2 hv12 e12 ev12 n2v1 hcx1 h2' h3' (by omega)
      · by_cases h2 : ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset u₂ ∩ ctx.I₀).card ≤ 1
        · have hex2_2 : ctx.ex u₂ = 2 := by omega
          have hcx2 : (G.neighborFinset u₂ ∩ ctx.C₀).card = 3 := by omega
          have h1' : 2 ≤ (H.neighborFinset u₁ ∩ ctx.I₀).card := by dsimp only [H]; omega
          have h3' : 3 ≤ (H.neighborFinset v₁ ∩ ctx.I₀).card := hv_ok v₁ (by simp) hv1 (by omega)
          exact kill_cx3_end hu2 hu1 hv1 hv2 h12.symm h2v1 h2v2 h1v1 h1v2 hv12 e12.symm ev12 n1v1 hcx2 h1' h3' (by omega)
        · have hcx1 : (G.neighborFinset u₁ ∩ ctx.C₀).card = 3 := by omega
          have h2' : 2 ≤ (H.neighborFinset u₂ ∩ ctx.I₀).card := by dsimp only [H]; omega
          have h3' : 3 ≤ (H.neighborFinset v₁ ∩ ctx.I₀).card := hv_ok v₁ (by simp) hv1 (by omega)
          exact kill_cx3_end hu1 hu2 hv1 hv2 h12 h1v1 h1v2 h2v1 h2v2 hv12 e12 ev12 n2v1 hcx1 h2' h3' (by omega)
    exact ⟨edge_ok haU hbU hcU hdU hab hac had hbc hbd hcd he_ab he_cd hn_ac hn_ad hn_bc hn_bd hes,
      edge_ok hcU hdU haU hbU hcd hac.symm hbc.symm had.symm hbd.symm hab he_cd he_ab
        (fun z => hn_ac z.symm) (fun z => hn_bc z.symm) (fun z => hn_ad z.symm) (fun z => hn_bd z.symm) (by omega)⟩
  rcases h_pair_ok with ⟨⟨ha2, hb2, ha3 | hb3⟩, ⟨hc2, hd2, hc3 | hd3⟩⟩
  · exact u4_p3_rule_M3 ctx hbU haU hcU hdU hab.symm hbc hbd hac had hcd he_ab.symm he_cd hn_bd hn_ac
      (by dsimp only [H] at hb2; exact hb2) (by dsimp only [H] at ha3; exact ha3)
      (by dsimp only [H] at hc3; exact hc3) (by dsimp only [H] at hd2; exact hd2)
  · exact u4_p3_rule_M3 ctx hbU haU hdU hcU hab.symm hbd hbc had hac hcd.symm he_ab.symm he_cd.symm hn_bc hn_ad
      (by dsimp only [H] at hb2; exact hb2) (by dsimp only [H] at ha3; exact ha3)
      (by dsimp only [H] at hd3; exact hd3) (by dsimp only [H] at hc2; exact hc2)
  · exact u4_p3_rule_M3 ctx haU hbU hcU hdU hab hac had hbc hbd hcd he_ab he_cd hn_ad hn_bc
      (by dsimp only [H] at ha2; exact ha2) (by dsimp only [H] at hb3; exact hb3)
      (by dsimp only [H] at hc3; exact hc3) (by dsimp only [H] at hd2; exact hd2)
  · exact u4_p3_rule_M3 ctx haU hbU hdU hcU hab had hac hbd hbc hcd.symm he_ab he_cd.symm hn_ac hn_bd
      (by dsimp only [H] at ha2; exact ha2) (by dsimp only [H] at hb3; exact hb3)
      (by dsimp only [H] at hd3; exact hd3) (by dsimp only [H] at hc2; exact hc2)

/-- Closure of `G[U] ≅ P₃ + K₁` inside `U4P3Ctx` (`Δ = 7`). -/
theorem u4_p3_p3_k1_d7 {V : Type*} [Fintype V] {G : SimpleGraph V} (ctx : U4P3Ctx G)
    {a b c d : V} (hU : ctx.U = {a, b, c, d})
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (he_ab : G.Adj a b) (he_bc : G.Adj b c)
    (hn_ac : ¬G.Adj a c) (hn_ad : ¬G.Adj a d) (hn_bd : ¬G.Adj b d) (hn_cd : ¬G.Adj c d) : False := by
  let H := edgeInducedGraph G ctx.S ctx.hS.1
  have haU : a ∈ ctx.U := hU ▸ by simp
  have hbU : b ∈ ctx.U := hU ▸ by simp
  have hcU : c ∈ ctx.U := hU ▸ by simp
  have hdU : d ∈ ctx.U := hU ▸ by simp
  have heGU : (G.induce (ctx.U : Set V)).edgeFinset.card = 2 := by
    have he := quad_edge_formula_ld8 G hU hab hac had hbc hbd hcd
    rw [if_pos he_ab, if_neg hn_ac, if_neg hn_ad, if_pos he_bc, if_neg hn_bd, if_neg hn_cd] at he; omega
  have hes : ctx.ex a + ctx.ex b + ctx.ex c + ctx.ex d ≤ 2 := by
    have h1 := ctx.h_ex_sum; rw [heGU, sum_quad_eq_ld8 ctx.ex hU hab hac had hbc hbd hcd] at h1; omega
  have hda : (G.neighborFinset a ∩ ctx.U).card = 1 := by rw [degIn_quad_a_d7 G hU hab hac had hbc hbd hcd, if_pos he_ab, if_neg hn_ac, if_neg hn_ad]
  have hdc : (G.neighborFinset c ∩ ctx.U).card = 1 := by rw [degIn_quad_c_d7 G hU hab hac had hbc hbd hcd, if_neg hn_ac, if_pos he_bc, if_neg hn_cd]
  have hdd : (G.neighborFinset d ∩ ctx.U).card = 0 := by rw [degIn_quad_d_d7 G hU hab hac had hbc hbd hcd, if_neg hn_ad, if_neg hn_bd, if_neg hn_cd]
  have hHa : 6 ≤ (H.neighborFinset a ∩ ctx.I₀).card + (G.neighborFinset a ∩ ctx.C₀).card + ctx.ex a := by
    have h1 := ctx.h_acct a haU; have h2 := (ctx.hrx_le a haU).1; dsimp only [H] at h1 ⊢; omega
  have hHc : 6 ≤ (H.neighborFinset c ∩ ctx.I₀).card + (G.neighborFinset c ∩ ctx.C₀).card + ctx.ex c := by
    have h1 := ctx.h_acct c hcU; have h2 := (ctx.hrx_le c hcU).1; dsimp only [H] at h1 ⊢; omega
  have hHd : 7 ≤ (H.neighborFinset d ∩ ctx.I₀).card + (G.neighborFinset d ∩ ctx.C₀).card + ctx.ex d := by
    have h1 := ctx.h_acct d hdU; have h2 := (ctx.hrx_le d hdU).1; dsimp only [H] at h1 ⊢; omega
  have hHd3 : 3 ≤ (H.neighborFinset d ∩ ctx.I₀).card := by
    by_contra hlt
    have hcxd := ctx.hcx_le d hdU
    have hed2 : ctx.ex d = 2 := by dsimp only [H] at hHd hlt; omega
    have hcx_d : (G.neighborFinset d ∩ ctx.C₀).card = 3 := by dsimp only [H] at hHd hlt; omega
    have hHd2 : 2 ≤ (H.neighborFinset d ∩ ctx.I₀).card := by dsimp only [H] at hHd ⊢; omega
    have hHa3 : 3 ≤ (H.neighborFinset a ∩ ctx.I₀).card := by have := ctx.hcx_le a haU; dsimp only [H] at hHa ⊢; omega
    have hHc3 : 3 ≤ (H.neighborFinset c ∩ ctx.I₀).card := by have := ctx.hcx_le c hcU; dsimp only [H] at hHc ⊢; omega
    have r_a := u4_p3_rule_P1 ctx hdU haU had.symm (fun z => hn_ad z.symm) hcx_d (by dsimp only [H] at hHd2; exact hHd2) (by dsimp only [H] at hHa3; omega)
    have r_c := u4_p3_rule_P1 ctx hdU hcU hcd.symm (fun z => hn_cd z.symm) hcx_d (by dsimp only [H] at hHd2; exact hHd2) (by dsimp only [H] at hHc3; omega)
    have hHa5 : 5 ≤ (H.neighborFinset a ∩ ctx.I₀).card := by dsimp only [H] at hHa ⊢; omega
    exact c0_pair_disjoint_nbrs_d7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI
      hdU haU hcU had.symm hcd.symm hac (fun z => hn_cd z.symm) hn_ac ctx.q_mem
      (adj_all_C0_of_cx3_d7 ctx hcx_d ctx.q ctx.q_mem) r_a.2
      (by dsimp only [H] at hHd2; exact hHd2) (by dsimp only [H] at hHa5; omega) (by dsimp only [H] at hHc3; exact hHc3)
  have kill_end1 : ∀ {u v w : V}, u ∈ ctx.U → v ∈ ctx.U → w ∈ ctx.U →
      u ≠ v → u ≠ w → u ≠ d → v ≠ w → v ≠ d → w ≠ d →
      G.Adj u v → G.Adj v w → ¬G.Adj w d →
      (G.neighborFinset u ∩ ctx.C₀).card = 3 →
      3 ≤ (H.neighborFinset w ∩ ctx.I₀).card → 4 ≤ (H.neighborFinset d ∩ ctx.I₀).card →
      ctx.ex d = 0 → False :=
    fun {u v w} hu hv hw huv huw hud hvw hvd hwd euv evw nwd hcxu hHw3 hHd4 hed0 => by
      have huC := adj_all_C0_of_cx3_d7 ctx hcxu
      have hd_cx1 : 1 ≤ (G.neighborFinset d ∩ ctx.C₀).card := by
        by_contra h0
        have hd7 : 6 ≤ (H.neighborFinset d ∩ ctx.I₀).card := by dsimp only [H] at hHd ⊢; omega
        exact no_cx0_deg6_when_q_hit_d7 ctx hu hdU (huC ctx.q ctx.q_mem) (by omega)
          (by dsimp only [H] at hd7; exact hd7)
      obtain ⟨c₀, hc0C, hdc0⟩ := exists_c0_nbr_of_cx_pos_d7 hd_cx1
      have huI : ∀ z ∈ ctx.U, z ∉ ctx.I₀ := fun z hz h => Finset.disjoint_left.mp ctx.disj_UI hz h
      have hz1 : 1 ≤ (G.neighborFinset w ∩ G.neighborFinset d ∩ ctx.I₀).card := by
        dsimp only [H] at hHw3 hHd4
        rcases inter_ge_of_nonadj_ld8 ctx.hC6 ctx.hS hwd nwd (huI w hw) (huI d hdU) with h | h <;> omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hz1
      have hz' := Finset.mem_inter.mp hz; have hzw := Finset.mem_inter.mp hz'.1
      have hUC : ∀ x ∈ ctx.U, ∀ y ∈ ctx.C₀, x ≠ y := fun x hx y hy h => Finset.disjoint_left.mp ctx.hdisj_UC hx (h ▸ hy)
      have hUI : ∀ x ∈ ctx.U, ∀ y ∈ ctx.I₀, x ≠ y := fun x hx y hy h => Finset.disjoint_left.mp ctx.disj_UI hx (h ▸ hy)
      have hCI : ∀ x ∈ ctx.C₀, ∀ y ∈ ctx.I₀, x ≠ y := fun x hx y hy h => Finset.disjoint_left.mp ctx.disj_CI hx (h ▸ hy)
      exact false_of_six_cycle_ld8 ctx.hC6 u v w z d c₀
        huv huw (hUI u hu z hz'.2) hud (hUC u hu c₀ hc0C)
        hvw (hUI v hv z hz'.2) hvd (hUC v hv c₀ hc0C)
        (hUI w hw z hz'.2) hwd (hUC w hw c₀ hc0C)
        (hUI d hdU z hz'.2).symm (hCI c₀ hc0C z hz'.2).symm (hUC d hdU c₀ hc0C)
        euv evw ((G.mem_neighborFinset w z).mp hzw.1) ((G.mem_neighborFinset d z).mp hzw.2).symm
        hdc0 (huC c₀ hc0C).symm
  have hHa2 : 2 ≤ (H.neighborFinset a ∩ ctx.I₀).card := by
    by_contra hlt
    have := ctx.hcx_le a haU; have := ctx.hcx_le c hcU; have := ctx.hcx_le d hdU
    dsimp only [H] at hHa hHc hHd hlt
    exact kill_end1 haU hbU hcU hab hac had hbc hbd hcd he_ab he_bc hn_cd (by omega)
      (by dsimp only [H]; omega) (by dsimp only [H]; omega) (by omega)
  have hHc2 : 2 ≤ (H.neighborFinset c ∩ ctx.I₀).card := by
    by_contra hlt
    have := ctx.hcx_le c hcU; have := ctx.hcx_le a haU; have := ctx.hcx_le d hdU
    dsimp only [H] at hHc hHa hHd hlt
    exact kill_end1 hcU hbU haU hbc.symm hac.symm hcd hab.symm hbd had he_bc.symm he_ab.symm hn_ad (by omega)
      (by dsimp only [H]; omega) (by dsimp only [H]; omega) (by omega)
  by_cases ha3 : 3 ≤ (H.neighborFinset a ∩ ctx.I₀).card
  · exact u4_p3_rule_M1 ctx hdU haU hbU hcU had.symm hbd.symm hcd.symm hab hac hbc
      he_ab he_bc (fun z => hn_ad z.symm) (fun z => hn_cd z.symm)
      (by dsimp only [H] at hHd3; exact hHd3) (by dsimp only [H] at ha3; exact ha3) (by dsimp only [H] at hHc2; exact hHc2)
  · by_cases hc3 : 3 ≤ (H.neighborFinset c ∩ ctx.I₀).card
    · exact u4_p3_rule_M1 ctx hdU hcU hbU haU hcd.symm hbd.symm had.symm hbc.symm hac.symm hab.symm
        he_bc.symm he_ab.symm (fun z => hn_cd z.symm) (fun z => hn_ad z.symm)
        (by dsimp only [H] at hHd3; exact hHd3) (by dsimp only [H] at hc3; exact hc3) (by dsimp only [H] at hHa2; exact hHa2)
    · have hca3 : (G.neighborFinset a ∩ ctx.C₀).card = 3 := by
        have := ctx.hcx_le a haU; have := ctx.hcx_le c hcU
        dsimp only [H] at hHa hHc ha3 hc3; omega
      have hcc3 : (G.neighborFinset c ∩ ctx.C₀).card = 3 := by
        have := ctx.hcx_le c hcU; dsimp only [H] at hHc hc3; omega
      have rc := u4_p3_rule_P1 ctx haU hcU hac hn_ac hca3 (by dsimp only [H] at hHa2; exact hHa2) (by dsimp only [H] at hHc2; exact hHc2)
      have := rc.1; omega

/-- Closure of `G[U] ≅ P₄` inside `U4P3Ctx` (`Δ = 7`). -/
theorem u4_p3_p4_d7 {V : Type*} [Fintype V] {G : SimpleGraph V} (ctx : U4P3Ctx G)
    {a b c d : V} (hU : ctx.U = {a, b, c, d})
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (he_ab : G.Adj a b) (he_bc : G.Adj b c) (he_cd : G.Adj c d)
    (hn_ac : ¬G.Adj a c) (hn_ad : ¬G.Adj a d) (hn_bd : ¬G.Adj b d) : False := by
  let H := edgeInducedGraph G ctx.S ctx.hS.1
  have haU : a ∈ ctx.U := hU ▸ by simp
  have hbU : b ∈ ctx.U := hU ▸ by simp
  have hcU : c ∈ ctx.U := hU ▸ by simp
  have hdU : d ∈ ctx.U := hU ▸ by simp
  have heGU : (G.induce (ctx.U : Set V)).edgeFinset.card = 3 := by
    have he := quad_edge_formula_ld8 G hU hab hac had hbc hbd hcd
    rw [if_pos he_ab, if_neg hn_ac, if_neg hn_ad, if_pos he_bc, if_neg hn_bd, if_pos he_cd] at he; omega
  have hes : ctx.ex a + ctx.ex b + ctx.ex c + ctx.ex d ≤ 1 := by
    have h1 := ctx.h_ex_sum; rw [heGU, sum_quad_eq_ld8 ctx.ex hU hab hac had hbc hbd hcd] at h1; omega
  have hda : (G.neighborFinset a ∩ ctx.U).card = 1 := by rw [degIn_quad_a_d7 G hU hab hac had hbc hbd hcd, if_pos he_ab, if_neg hn_ac, if_neg hn_ad]
  have hdb : (G.neighborFinset b ∩ ctx.U).card = 2 := by rw [degIn_quad_b_d7 G hU hab hac had hbc hbd hcd, if_pos he_ab, if_pos he_bc, if_neg hn_bd]
  have hdc : (G.neighborFinset c ∩ ctx.U).card = 2 := by rw [degIn_quad_c_d7 G hU hab hac had hbc hbd hcd, if_neg hn_ac, if_pos he_bc, if_pos he_cd]
  have hdd : (G.neighborFinset d ∩ ctx.U).card = 1 := by rw [degIn_quad_d_d7 G hU hab hac had hbc hbd hcd, if_neg hn_ad, if_neg hn_bd, if_pos he_cd]
  have hHa : 6 ≤ (H.neighborFinset a ∩ ctx.I₀).card + (G.neighborFinset a ∩ ctx.C₀).card + ctx.ex a := by
    have h1 := ctx.h_acct a haU; have h2 := (ctx.hrx_le a haU).1; dsimp only [H] at h1 ⊢; omega
  have hHb : 5 ≤ (H.neighborFinset b ∩ ctx.I₀).card + (G.neighborFinset b ∩ ctx.C₀).card + ctx.ex b := by
    have h1 := ctx.h_acct b hbU; have h2 := (ctx.hrx_le b hbU).1; dsimp only [H] at h1 ⊢; omega
  have hHc : 5 ≤ (H.neighborFinset c ∩ ctx.I₀).card + (G.neighborFinset c ∩ ctx.C₀).card + ctx.ex c := by
    have h1 := ctx.h_acct c hcU; have h2 := (ctx.hrx_le c hcU).1; dsimp only [H] at h1 ⊢; omega
  have hHd : 6 ≤ (H.neighborFinset d ∩ ctx.I₀).card + (G.neighborFinset d ∩ ctx.C₀).card + ctx.ex d := by
    have h1 := ctx.h_acct d hdU; have h2 := (ctx.hrx_le d hdU).1; dsimp only [H] at h1 ⊢; omega
  have end_le2 : ∀ {x₁ x₂ x₃ x₄ : V}, x₁ ∈ ctx.U → x₂ ∈ ctx.U → x₃ ∈ ctx.U → x₄ ∈ ctx.U →
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₁ ≠ x₄ → x₂ ≠ x₃ → x₂ ≠ x₄ → x₃ ≠ x₄ →
      G.Adj x₁ x₂ → G.Adj x₂ x₃ → G.Adj x₃ x₄ → ¬G.Adj x₁ x₄ →
      6 ≤ (H.neighborFinset x₁ ∩ ctx.I₀).card + (G.neighborFinset x₁ ∩ ctx.C₀).card + ctx.ex x₁ →
      6 ≤ (H.neighborFinset x₄ ∩ ctx.I₀).card + (G.neighborFinset x₄ ∩ ctx.C₀).card + ctx.ex x₄ →
      ctx.ex x₁ + ctx.ex x₄ ≤ 1 → (G.neighborFinset x₁ ∩ ctx.C₀).card ≤ 2 :=
    fun {x₁ x₂ x₃ x₄} hx1 hx2 hx3 hx4 h12 h13 h14 h23 h24 h34 e12 e23 e34 n14 l1 l4 hex14 => by
      by_contra hgt
      have hcx1 : (G.neighborFinset x₁ ∩ ctx.C₀).card = 3 := by have := ctx.hcx_le x₁ hx1; omega
      have hx4_0 : (G.neighborFinset x₄ ∩ ctx.C₀).card = 0 := by
        by_contra h; exact u4_p3_p4_adj3_c6 ctx hx1 hx2 hx3 hx4 h12 h13 h14 h23 h24 h34 e12 e23 e34 hcx1 (by omega)
      by_cases he4_0 : ctx.ex x₄ = 0
      · exact no_cx0_deg6_when_q_hit_d7 ctx hx1 hx4 (adj_all_C0_of_cx3_d7 ctx hcx1 ctx.q ctx.q_mem) hx4_0
          (by dsimp only [H] at l4 ⊢; omega)
      · have hx1_2 : 2 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset x₁ ∩ ctx.I₀).card := by
          dsimp only [H] at l1; omega
        have hx4_2 : 2 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset x₄ ∩ ctx.I₀).card := by
          dsimp only [H] at l4; omega
        have r4 := u4_p3_rule_P1 ctx hx1 hx4 h14 n14 hcx1 hx1_2 hx4_2
        omega
  have hca_le2 : (G.neighborFinset a ∩ ctx.C₀).card ≤ 2 :=
    end_le2 haU hbU hcU hdU hab hac had hbc hbd hcd he_ab he_bc he_cd hn_ad hHa hHd (by omega)
  have hcd_le2 : (G.neighborFinset d ∩ ctx.C₀).card ≤ 2 :=
    end_le2 hdU hcU hbU haU hcd.symm hbd.symm had.symm hbc.symm hac.symm hab.symm
      he_cd.symm he_bc.symm he_ab.symm (fun z => hn_ad z.symm) hHd hHa (by omega)
  have hHa3 : 3 ≤ (H.neighborFinset a ∩ ctx.I₀).card := by dsimp only [H] at hHa ⊢; omega
  have hHd3 : 3 ≤ (H.neighborFinset d ∩ ctx.I₀).card := by dsimp only [H] at hHd ⊢; omega
  have kill_mid_cx3 : ∀ {x₁ x₂ x₃ x₄ : V}, x₁ ∈ ctx.U → x₂ ∈ ctx.U → x₃ ∈ ctx.U → x₄ ∈ ctx.U →
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₁ ≠ x₄ → x₂ ≠ x₃ → x₂ ≠ x₄ → x₃ ≠ x₄ →
      G.Adj x₁ x₂ → G.Adj x₂ x₃ → G.Adj x₃ x₄ → ¬G.Adj x₁ x₃ → ¬G.Adj x₂ x₄ →
      5 ≤ (H.neighborFinset x₂ ∩ ctx.I₀).card + (G.neighborFinset x₂ ∩ ctx.C₀).card + ctx.ex x₂ →
      6 ≤ (H.neighborFinset x₄ ∩ ctx.I₀).card + (G.neighborFinset x₄ ∩ ctx.C₀).card + ctx.ex x₄ →
      (G.neighborFinset x₄ ∩ ctx.C₀).card ≤ 2 → ctx.ex x₂ + ctx.ex x₄ ≤ 1 →
      3 ≤ (H.neighborFinset x₁ ∩ ctx.I₀).card → 2 ≤ (H.neighborFinset x₃ ∩ ctx.I₀).card →
      (G.neighborFinset x₂ ∩ ctx.C₀).card = 3 → False :=
    fun {x₁ x₂ x₃ x₄} hx1 hx2 hx3 hx4 h12 h13 h14 h23 h24 h34 e12 e23 e34 n13 n24 l2 l4 hc4 hex24 h1_3 h3_2 hcx2 => by
      have hx2C := adj_all_C0_of_cx3_d7 ctx hcx2
      have h4_1 : 1 ≤ (G.neighborFinset x₄ ∩ ctx.C₀).card := by
        by_contra h0
        have hx4_0 : (G.neighborFinset x₄ ∩ ctx.C₀).card = 0 := by omega
        by_cases he4_0 : ctx.ex x₄ = 0
        · exact no_cx0_deg6_when_q_hit_d7 ctx hx2 hx4 (hx2C ctx.q ctx.q_mem) hx4_0
            (by dsimp only [H] at l4 ⊢; omega)
        · have r4 := u4_p3_rule_P1 ctx hx2 hx4 h24 n24 hcx2
            (by dsimp only [H] at l2; omega) (by dsimp only [H] at l4; omega)
          omega
      obtain ⟨c₀, hc0C, hx4c0⟩ := exists_c0_nbr_of_cx_pos_d7 h4_1
      have huI : ∀ u ∈ ctx.U, u ∉ ctx.I₀ := fun u hu h => Finset.disjoint_left.mp ctx.disj_UI hu h
      have hz1 : 1 ≤ (G.neighborFinset x₁ ∩ G.neighborFinset x₃ ∩ ctx.I₀).card := by
        dsimp only [H] at h1_3 h3_2
        rcases inter_ge_of_nonadj_ld8 ctx.hC6 ctx.hS h13 n13 (huI x₁ hx1) (huI x₃ hx3) with h | h <;> omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hz1
      have hz' := Finset.mem_inter.mp hz; have hz13 := Finset.mem_inter.mp hz'.1
      have hUC : ∀ u ∈ ctx.U, ∀ c ∈ ctx.C₀, u ≠ c := fun u hu c hc h => Finset.disjoint_left.mp ctx.hdisj_UC hu (h ▸ hc)
      have hUI : ∀ u ∈ ctx.U, ∀ w ∈ ctx.I₀, u ≠ w := fun u hu w hw h => Finset.disjoint_left.mp ctx.disj_UI hu (h ▸ hw)
      have hCI : ∀ c ∈ ctx.C₀, ∀ w ∈ ctx.I₀, c ≠ w := fun c hc w hw h => Finset.disjoint_left.mp ctx.disj_CI hc (h ▸ hw)
      exact false_of_six_cycle_ld8 ctx.hC6 x₂ x₁ z x₃ x₄ c₀
        h12.symm (hUI x₂ hx2 z hz'.2) h23 h24 (hUC x₂ hx2 c₀ hc0C)
        (hUI x₁ hx1 z hz'.2) h13 h14 (hUC x₁ hx1 c₀ hc0C)
        (hUI x₃ hx3 z hz'.2).symm (hUI x₄ hx4 z hz'.2).symm (hCI c₀ hc0C z hz'.2).symm
        h34 (hUC x₃ hx3 c₀ hc0C) (hUC x₄ hx4 c₀ hc0C)
        e12.symm ((G.mem_neighborFinset x₁ z).mp hz13.1) ((G.mem_neighborFinset x₃ z).mp hz13.2).symm
        e34 hx4c0 (hx2C c₀ hc0C).symm
  have hHb2 : 2 ≤ (H.neighborFinset b ∩ ctx.I₀).card := by
    by_contra hlt
    have hcb3 : (G.neighborFinset b ∩ ctx.C₀).card = 3 := by have := ctx.hcx_le b hbU; dsimp only [H] at hHb hlt; omega
    have heb1 : ctx.ex b = 1 := by dsimp only [H] at hHb hlt; omega
    have hHc2 : 2 ≤ (H.neighborFinset c ∩ ctx.I₀).card := by have := ctx.hcx_le c hcU; dsimp only [H] at hHc ⊢; omega
    exact kill_mid_cx3 haU hbU hcU hdU hab hac had hbc hbd hcd he_ab he_bc he_cd hn_ac hn_bd
      hHb hHd hcd_le2 (by omega) hHa3 hHc2 hcb3
  have hHc2 : 2 ≤ (H.neighborFinset c ∩ ctx.I₀).card := by
    by_contra hlt
    have hcc3 : (G.neighborFinset c ∩ ctx.C₀).card = 3 := by have := ctx.hcx_le c hcU; dsimp only [H] at hHc hlt; omega
    have hec1 : ctx.ex c = 1 := by dsimp only [H] at hHc hlt; omega
    exact kill_mid_cx3 hdU hcU hbU haU hcd.symm hbd.symm had.symm hbc.symm hac.symm hab.symm
      he_cd.symm he_bc.symm he_ab.symm (fun z => hn_bd z.symm) (fun z => hn_ac z.symm)
      hHc hHa hca_le2 (by omega) hHd3 hHb2 hcc3
  have hcb_le2 : (G.neighborFinset b ∩ ctx.C₀).card ≤ 2 := by
    by_contra hgt
    exact kill_mid_cx3 haU hbU hcU hdU hab hac had hbc hbd hcd he_ab he_bc he_cd hn_ac hn_bd
      hHb hHd hcd_le2 (by omega) hHa3 hHc2 (by have := ctx.hcx_le b hbU; omega)
  have hcc_le2 : (G.neighborFinset c ∩ ctx.C₀).card ≤ 2 := by
    by_contra hgt
    exact kill_mid_cx3 hdU hcU hbU haU hcd.symm hbd.symm had.symm hbc.symm hac.symm hab.symm
      he_cd.symm he_bc.symm he_ab.symm (fun z => hn_bd z.symm) (fun z => hn_ac z.symm)
      hHc hHa hca_le2 (by omega) hHd3 hHb2 (by have := ctx.hcx_le c hcU; omega)
  by_cases hbc_s : ctx.ex b = 0
  · have hHb3 : 3 ≤ (H.neighborFinset b ∩ ctx.I₀).card := by dsimp only [H] at hHb ⊢; omega
    dsimp only [H] at hHa3 hHb3 hHc2 hHd3
    exact u4_p4_diag23_contra ctx.hC6 ctx.hS ctx.disj_UI hdU hcU hbU haU
      hcd.symm hbd.symm had.symm hbc.symm hac.symm hab.symm he_cd.symm he_ab.symm
      (fun z => hn_bd z.symm) (fun z => hn_ac z.symm) hHd3 hHc2 hHb3 (by omega)
  · have hHc3 : 3 ≤ (H.neighborFinset c ∩ ctx.I₀).card := by dsimp only [H] at hHc ⊢; omega
    dsimp only [H] at hHa3 hHb2 hHc3 hHd3
    exact u4_p4_diag23_contra ctx.hC6 ctx.hS ctx.disj_UI haU hbU hcU hdU
      hab hac had hbc hbd hcd he_ab he_cd hn_ac hn_bd hHa3 hHb2 hHc3 (by omega)

end LD7
