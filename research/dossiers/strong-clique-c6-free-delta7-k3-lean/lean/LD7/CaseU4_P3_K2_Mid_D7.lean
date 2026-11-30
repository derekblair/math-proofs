/-
  `LD7/CaseU4_P3_K2_Mid_D7.lean`: Mid-stage helpers for `K₂ + 2K₁` inside `U4P3Ctx`
  (killing `|Hₐ| ≤ 1`, `cx x = 3` under `2 ≤ |H|`, and `ex c = 3` / `ex d = 3`).
-/

import LD7.CaseU4_P3_K2_Helpers_D7

namespace LD7

open scoped Classical
open SimpleGraph CCKP43 LD3 LD8

lemma k2_cx_a3_ex_a2_kill {V : Type*} [Fintype V] {G : SimpleGraph V} (ctx : U4P3Ctx G)
    {a b c d : V} (haU : a ∈ ctx.U) (hbU : b ∈ ctx.U) (hcU : c ∈ ctx.U) (hdU : d ∈ ctx.U)
    (_hab : a ≠ b) (_hac : a ≠ c) (_had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hn_bc : ¬G.Adj b c) (hn_bd : ¬G.Adj b d) (hn_cd : ¬G.Adj c d)
    (hcx_a : (G.neighborFinset a ∩ ctx.C₀).card = 3)
    (hes_bcd : ctx.ex b + ctx.ex c + ctx.ex d ≤ 1)
    (hHb_lb : 6 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset b ∩ ctx.I₀).card + (G.neighborFinset b ∩ ctx.C₀).card + ctx.ex b)
    (hHc_lb : 7 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset c ∩ ctx.I₀).card + (G.neighborFinset c ∩ ctx.C₀).card + ctx.ex c)
    (hHd_lb : 7 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset d ∩ ctx.I₀).card + (G.neighborFinset d ∩ ctx.C₀).card + ctx.ex d)
    (hrxI_b : ((G.neighborFinset b \ (edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset b) ∩ ctx.I₀).card ≤ ctx.ex b)
    (hrxI_c : ((G.neighborFinset c \ (edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset c) ∩ ctx.I₀).card ≤ ctx.ex c)
    (hrxI_d : ((G.neighborFinset d \ (edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset d) ∩ ctx.I₀).card ≤ ctx.ex d) :
    False := by
  have haC := adj_all_C0_of_cx3_d7 ctx hcx_a
  have hHb2 : 2 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset b ∩ ctx.I₀).card := by have := ctx.hcx_le b hbU; omega
  have hHc3 : 3 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset c ∩ ctx.I₀).card := by have := ctx.hcx_le c hcU; omega
  have hHd3 : 3 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset d ∩ ctx.I₀).card := by have := ctx.hcx_le d hdU; omega
  have no3 : ∀ {x y z : V}, x ∈ ctx.U → y ∈ ctx.U → z ∈ ctx.U → x ≠ y → x ≠ z → y ≠ z →
      ¬G.Adj x y → ¬G.Adj x z → ¬G.Adj y z →
      2 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset x ∩ ctx.I₀).card →
      2 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset y ∩ ctx.I₀).card →
      2 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset z ∩ ctx.I₀).card →
      4 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset y ∩ ctx.I₀).card + (G.neighborFinset y ∩ ctx.C₀).card →
      4 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset z ∩ ctx.I₀).card + (G.neighborFinset z ∩ ctx.C₀).card →
      (G.neighborFinset x ∩ ctx.C₀).card = 3 → False :=
    fun hx hy hz hxy hxz hyz nxy nxz nyz hx2 hy2 hz2 ly lz hcx3 => by
      have ry := u4_p3_rule_P1 ctx hx hy hxy nxy hcx3 hx2 hy2
      have rz := u4_p3_rule_P1 ctx hx hz hxz nxz hcx3 hx2 hz2
      exact c0_pair_disjoint_nbrs_d7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI hx hy hz hxy hxz hyz
        nxz nyz ctx.q_mem (adj_all_C0_of_cx3_d7 ctx hcx3 ctx.q ctx.q_mem) ry.2 hx2
        (by have := ry.1; omega) (by have := rz.1; omega)
  have hcb_le2 : (G.neighborFinset b ∩ ctx.C₀).card ≤ 2 := by
    by_contra hgt; exact no3 hbU hcU hdU hbc hbd hcd hn_bc hn_bd hn_cd hHb2 (by omega) (by omega) (by omega) (by omega)
      (by have := ctx.hcx_le b hbU; omega)
  have hcc_le2 : (G.neighborFinset c ∩ ctx.C₀).card ≤ 2 := by
    by_contra hgt; exact no3 hcU hbU hdU hbc.symm hcd hbd (fun z => hn_bc z.symm) hn_cd hn_bd (by omega) hHb2 (by omega) (by omega) (by omega)
      (by have := ctx.hcx_le c hcU; omega)
  have hcd_le2 : (G.neighborFinset d ∩ ctx.C₀).card ≤ 2 := by
    by_contra hgt; exact no3 hdU hbU hcU hbd.symm hcd.symm hbc (fun z => hn_bd z.symm) (fun z => hn_cd z.symm) hn_bc (by omega) hHb2 (by omega) (by omega) (by omega)
      (by have := ctx.hcx_le d hdU; omega)
  have hHb3 : 3 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset b ∩ ctx.I₀).card := by omega
  have hHc4 : 4 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset c ∩ ctx.I₀).card := by omega
  have hHd4 : 4 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset d ∩ ctx.I₀).card := by omega
  have hC0_edge : ∀ y ∈ ctx.U, ∀ c₁ ∈ ctx.C₀, G.Adj y c₁ →
      ∃ c₂ ∈ ctx.C₀, c₁ ≠ c₂ ∧ (edgeInducedGraph G ctx.S ctx.hS.1).Adj c₁ c₂ := fun _ _ c₁ hc1' _ => by
    rw [ctx.hC_eq] at hc1'; simp only [Finset.mem_insert, Finset.mem_singleton] at hc1'
    rcases hc1' with rfl | rfl | rfl
    · exact ⟨ctx.q, ctx.q_mem, ctx.hpq, ctx.hpqH⟩
    · exact ⟨ctx.p, ctx.p_mem, ctx.hpq.symm, ctx.hpqH.symm⟩
    · exact ⟨ctx.q, ctx.q_mem, ctx.hqr.symm, ctx.hqrH.symm⟩
  have no_ex0_cx0 : ∀ {x : V}, x ∈ ctx.U → ctx.ex x = 0 → (G.neighborFinset x ∩ ctx.C₀).card = 0 →
      6 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset x ∩ ctx.I₀).card → False := fun hx _ hx0 hx6 =>
    no_cx0_deg6_when_q_hit_d7 ctx haU hx (haC ctx.q ctx.q_mem) hx0 hx6
  have all_pos_contra : 1 ≤ (G.neighborFinset b ∩ ctx.C₀).card → 1 ≤ (G.neighborFinset c ∩ ctx.C₀).card →
      1 ≤ (G.neighborFinset d ∩ ctx.C₀).card → False := fun hb1 hc1 hd1 =>
    k2_indep_triple_disj_all_pos_contra ctx hbU hcU hdU hbc hbd hcd hn_bc hn_bd hn_cd hHb3 (by omega) (by omega) hb1 hc1 hd1
  by_cases heb1 : ctx.ex b = 1
  · have hc1 : 1 ≤ (G.neighborFinset c ∩ ctx.C₀).card := by by_contra h0; exact no_ex0_cx0 hcU (by omega) (by omega) (by omega)
    have hd1 : 1 ≤ (G.neighborFinset d ∩ ctx.C₀).card := by by_contra h0; exact no_ex0_cx0 hdU (by omega) (by omega) (by omega)
    by_cases hb0 : (G.neighborFinset b ∩ ctx.C₀).card = 0
    · exact u4_three_indep_sum ctx.hC6 ctx.hS ctx.disj_UI hbU hcU hdU hbc hbd hcd hn_bc hn_cd hn_bd
        (by omega) (by omega) (by omega) (by omega)
    · exact all_pos_contra (by omega) hc1 hd1
  · by_cases hec1 : ctx.ex c = 1
    · have hb1 : 1 ≤ (G.neighborFinset b ∩ ctx.C₀).card := by by_contra h0; exact no_ex0_cx0 hbU (by omega) (by omega) (by omega)
      have hd1 : 1 ≤ (G.neighborFinset d ∩ ctx.C₀).card := by by_contra h0; exact no_ex0_cx0 hdU (by omega) (by omega) (by omega)
      by_cases hc0 : (G.neighborFinset c ∩ ctx.C₀).card = 0
      · exact quad_cx0_kill_d7 ctx.hdeg7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI hC0_edge
          hcU hbU hbc.symm (fun z => hn_bc z.symm) hc0 (by omega) hHb3 hb1
      · exact all_pos_contra hb1 (by omega) hd1
    · by_cases hed1 : ctx.ex d = 1
      · have hb1 : 1 ≤ (G.neighborFinset b ∩ ctx.C₀).card := by by_contra h0; exact no_ex0_cx0 hbU (by omega) (by omega) (by omega)
        have hc1 : 1 ≤ (G.neighborFinset c ∩ ctx.C₀).card := by by_contra h0; exact no_ex0_cx0 hcU (by omega) (by omega) (by omega)
        by_cases hd0 : (G.neighborFinset d ∩ ctx.C₀).card = 0
        · exact quad_cx0_kill_d7 ctx.hdeg7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI hC0_edge
            hdU hbU hbd.symm (fun z => hn_bd z.symm) hd0 (by omega) hHb3 hb1
        · exact all_pos_contra hb1 hc1 (by omega)
      · have hb1 : 1 ≤ (G.neighborFinset b ∩ ctx.C₀).card := by by_contra h0; exact no_ex0_cx0 hbU (by omega) (by omega) (by omega)
        have hc1 : 1 ≤ (G.neighborFinset c ∩ ctx.C₀).card := by by_contra h0; exact no_ex0_cx0 hcU (by omega) (by omega) (by omega)
        have hd1 : 1 ≤ (G.neighborFinset d ∩ ctx.C₀).card := by by_contra h0; exact no_ex0_cx0 hdU (by omega) (by omega) (by omega)
        exact all_pos_contra hb1 hc1 hd1

lemma k2_ge2_cx_le2 {V : Type*} [Fintype V] {G : SimpleGraph V} (ctx : U4P3Ctx G)
    {a b c d : V} (haU : a ∈ ctx.U) (hbU : b ∈ ctx.U) (hcU : c ∈ ctx.U) (hdU : d ∈ ctx.U)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (he_ab : G.Adj a b) (hn_ac : ¬G.Adj a c) (hn_ad : ¬G.Adj a d)
    (hn_bc : ¬G.Adj b c) (hn_bd : ¬G.Adj b d) (hn_cd : ¬G.Adj c d)
    (hes : ctx.ex a + ctx.ex b + ctx.ex c + ctx.ex d ≤ 3)
    (hHa_lb : 6 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset a ∩ ctx.I₀).card + (G.neighborFinset a ∩ ctx.C₀).card + ctx.ex a)
    (hHb_lb : 6 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset b ∩ ctx.I₀).card + (G.neighborFinset b ∩ ctx.C₀).card + ctx.ex b)
    (hHc_lb : 7 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset c ∩ ctx.I₀).card + (G.neighborFinset c ∩ ctx.C₀).card + ctx.ex c)
    (hHd_lb : 7 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset d ∩ ctx.I₀).card + (G.neighborFinset d ∩ ctx.C₀).card + ctx.ex d)
    (hHa2 : 2 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset a ∩ ctx.I₀).card)
    (hHb2 : 2 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset b ∩ ctx.I₀).card)
    (hHc2 : 2 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset c ∩ ctx.I₀).card)
    (hHd2 : 2 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset d ∩ ctx.I₀).card) :
    (G.neighborFinset a ∩ ctx.C₀).card ≤ 2 ∧ (G.neighborFinset b ∩ ctx.C₀).card ≤ 2 ∧
    (G.neighborFinset c ∩ ctx.C₀).card ≤ 2 ∧ (G.neighborFinset d ∩ ctx.C₀).card ≤ 2 := by
  have kill_iso_cx3 : ∀ {x y : V}, x ∈ ctx.U → y ∈ ctx.U → x ≠ a → x ≠ b → x ≠ y →
      y ≠ a → y ≠ b → ¬G.Adj x a → ¬G.Adj x b → ¬G.Adj x y → ¬G.Adj y a → ¬G.Adj y b →
      2 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset x ∩ ctx.I₀).card →
      2 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset y ∩ ctx.I₀).card →
      ctx.ex x + ctx.ex a + ctx.ex b + ctx.ex y ≤ 3 →
      7 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset x ∩ ctx.I₀).card + (G.neighborFinset x ∩ ctx.C₀).card + ctx.ex x →
      7 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset y ∩ ctx.I₀).card + (G.neighborFinset y ∩ ctx.C₀).card + ctx.ex y →
      (G.neighborFinset x ∩ ctx.C₀).card = 3 → False :=
    fun {x y} hx hy hxa hxb hxy hya hyb nxa nxb nxy nya nyb hx2 hy2 he4 lx ly hcx3 => by
      have ra := u4_p3_rule_P1 ctx hx haU hxa nxa hcx3 hx2 hHa2
      have rb := u4_p3_rule_P1 ctx hx hbU hxb nxb hcx3 hx2 hHb2
      have ry := u4_p3_rule_P1 ctx hx hy hxy nxy hcx3 hx2 hy2
      by_cases hx3 : 3 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset x ∩ ctx.I₀).card
      · have hhb_or_y : 3 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset b ∩ ctx.I₀).card ∨
            3 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset y ∩ ctx.I₀).card := by
          have := rb.1; have := ry.1; omega
        rcases hhb_or_y with hb3 | hy3
        · exact c0_pair_disjoint_nbrs_d7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI hy hbU hx hyb hxy.symm hxb.symm
            (fun z => nxy z.symm) (fun z => nxb z.symm) ctx.q_mem ry.2 rb.2 (by have := ry.1; omega) hb3 hx3
        · exact c0_pair_disjoint_nbrs_d7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI hbU hy hx hyb.symm hxb.symm hxy.symm
            (fun z => nxb z.symm) (fun z => nxy z.symm) ctx.q_mem rb.2 ry.2 hHb2 hy3 hx3
      · have := ra.1; have := rb.1; have := ry.1
        exact c0_pair_disjoint_nbrs_d7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI haU hbU hy hab hya.symm hyb.symm
          (fun z => nya z.symm) (fun z => nyb z.symm) ctx.q_mem ra.2 rb.2 (by omega) (by omega) (by omega)
  have hcc_le2 : (G.neighborFinset c ∩ ctx.C₀).card ≤ 2 := by
    by_contra hgt
    exact kill_iso_cx3 hcU hdU hac.symm hbc.symm hcd had.symm hbd.symm (fun z => hn_ac z.symm) (fun z => hn_bc z.symm)
      hn_cd (fun z => hn_ad z.symm) (fun z => hn_bd z.symm) hHc2 hHd2 (by omega) hHc_lb hHd_lb (by have := ctx.hcx_le c hcU; omega)
  have hcd_le2 : (G.neighborFinset d ∩ ctx.C₀).card ≤ 2 := by
    by_contra hgt
    exact kill_iso_cx3 hdU hcU had.symm hbd.symm hcd.symm hac.symm hbc.symm (fun z => hn_ad z.symm) (fun z => hn_bd z.symm)
      (fun z => hn_cd z.symm) (fun z => hn_ac z.symm) (fun z => hn_bc z.symm) hHd2 hHc2 (by omega) hHd_lb hHc_lb
      (by have := ctx.hcx_le d hdU; omega)
  have kill_edge_cx3 : ∀ {u₁ u₂ : V}, u₁ ∈ ctx.U → u₂ ∈ ctx.U → u₁ ≠ u₂ → u₁ ≠ c → u₁ ≠ d → u₂ ≠ c → u₂ ≠ d →
      G.Adj u₁ u₂ → ¬G.Adj u₁ c → ¬G.Adj u₁ d → ¬G.Adj u₂ c → ¬G.Adj u₂ d →
      2 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset u₁ ∩ ctx.I₀).card →
      2 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset u₂ ∩ ctx.I₀).card →
      ctx.ex u₁ + ctx.ex u₂ + ctx.ex c + ctx.ex d ≤ 3 →
      6 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset u₁ ∩ ctx.I₀).card + (G.neighborFinset u₁ ∩ ctx.C₀).card + ctx.ex u₁ →
      6 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset u₂ ∩ ctx.I₀).card + (G.neighborFinset u₂ ∩ ctx.C₀).card + ctx.ex u₂ →
      (G.neighborFinset u₁ ∩ ctx.C₀).card = 3 → False :=
    fun {u₁ u₂} hu1 hu2 h12 h1c h1d h2c h2d e12 n1c n1d n2c n2d hu1_2 hu2_2 hes' l1 l2 hcx1 => by
      have rc := u4_p3_rule_P1 ctx hu1 hcU h1c n1c hcx1 hu1_2 hHc2
      have rd := u4_p3_rule_P1 ctx hu1 hdU h1d n1d hcx1 hu1_2 hHd2
      have hHc3' : 3 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset c ∩ ctx.I₀).card := by have := rc.1; omega
      have hHd3' : 3 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset d ∩ ctx.I₀).card := by have := rd.1; omega
      by_cases h2p : G.Adj u₂ ctx.p
      · exact k2_edge_pqc_c6 ctx hu2 hu1 hcU h12.symm h2c h1c e12.symm n1c ctx.p_mem ctx.q_mem ctx.hpq ctx.hpqH h2p rc.2 hu1_2 hHc2
      · by_cases h2r : G.Adj u₂ ctx.r
        · exact k2_edge_pqc_c6 ctx hu2 hu1 hcU h12.symm h2c h1c e12.symm n1c ctx.r_mem ctx.q_mem ctx.hqr.symm ctx.hqrH.symm h2r rc.2 hu1_2 hHc2
        · have hu2_cx1 : (G.neighborFinset u₂ ∩ ctx.C₀).card ≤ 1 := by
            have hsub : G.neighborFinset u₂ ∩ ctx.C₀ ⊆ {ctx.q} := fun w hw => by
              have hw' := Finset.mem_inter.mp hw
              have hwc : w = ctx.p ∨ w = ctx.q ∨ w = ctx.r := by simpa [ctx.hC_eq] using hw'.2
              rcases hwc with hp | hq | hr
              · exact absurd ((G.mem_neighborFinset u₂ w).mp hw'.1) (hp ▸ h2p)
              · rw [hq]; exact Finset.mem_singleton_self ctx.q
              · exact absurd ((G.mem_neighborFinset u₂ w).mp hw'.1) (hr ▸ h2r)
            exact (Finset.card_le_card hsub).trans (by simp)
          by_cases h2_3 : 3 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset u₂ ∩ ctx.I₀).card
          · exact c0_pair_disjoint_nbrs_d7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI
              hcU hdU hu2 hcd h2c.symm h2d.symm (fun z => n2c z.symm) (fun z => n2d z.symm)
              ctx.q_mem rc.2 rd.2 (by omega) hHd3' h2_3
          · have he2_3 : 3 ≤ ctx.ex u₂ := by omega
            exact c0_pair_disjoint_nbrs_d7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI
              hcU hdU hu1 hcd h1c.symm h1d.symm (fun z => n1c z.symm) (fun z => n1d z.symm)
              ctx.q_mem rc.2 rd.2 (by omega) hHd3' (by omega)
  have hca_le2 : (G.neighborFinset a ∩ ctx.C₀).card ≤ 2 := by
    by_contra hgt; exact kill_edge_cx3 haU hbU hab hac had hbc hbd he_ab hn_ac hn_ad hn_bc hn_bd hHa2 hHb2 hes hHa_lb hHb_lb
      (by have := ctx.hcx_le a haU; omega)
  have hcb_le2 : (G.neighborFinset b ∩ ctx.C₀).card ≤ 2 := by
    by_contra hgt; exact kill_edge_cx3 hbU haU hab.symm hbc hbd hac had he_ab.symm hn_bc hn_bd hn_ac hn_ad hHb2 hHa2 (by omega) hHb_lb hHa_lb
      (by have := ctx.hcx_le b hbU; omega)
  exact ⟨hca_le2, hcb_le2, hcc_le2, hcd_le2⟩

lemma k2_ex_c3_ge2_kill {V : Type*} [Fintype V] {G : SimpleGraph V} (ctx : U4P3Ctx G)
    {a b c d : V} (haU : a ∈ ctx.U) (hbU : b ∈ ctx.U) (hcU : c ∈ ctx.U) (hdU : d ∈ ctx.U)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (he_ab : G.Adj a b) (hn_ac : ¬G.Adj a c) (hn_ad : ¬G.Adj a d)
    (hn_bc : ¬G.Adj b c) (hn_bd : ¬G.Adj b d) (hn_cd : ¬G.Adj c d)
    (_hca2 : (G.neighborFinset a ∩ ctx.C₀).card ≤ 2) (_hcb2 : (G.neighborFinset b ∩ ctx.C₀).card ≤ 2)
    (hcc2 : (G.neighborFinset c ∩ ctx.C₀).card ≤ 2) (_hcd2 : (G.neighborFinset d ∩ ctx.C₀).card ≤ 2)
    (hex_c3 : ctx.ex c ≤ 3)
    (hHa_lb : 6 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset a ∩ ctx.I₀).card + (G.neighborFinset a ∩ ctx.C₀).card)
    (hHb_lb : 6 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset b ∩ ctx.I₀).card + (G.neighborFinset b ∩ ctx.C₀).card)
    (hHc_lb : 7 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset c ∩ ctx.I₀).card + (G.neighborFinset c ∩ ctx.C₀).card + ctx.ex c)
    (hHd_lb : 7 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset d ∩ ctx.I₀).card + (G.neighborFinset d ∩ ctx.C₀).card) :
    False := by
  have hHa4 : 4 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset a ∩ ctx.I₀).card := by omega
  have hHb4 : 4 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset b ∩ ctx.I₀).card := by omega
  have hHd5 : 5 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset d ∩ ctx.I₀).card := by omega
  have hC0_edge : ∀ y ∈ ctx.U, ∀ c₁ ∈ ctx.C₀, G.Adj y c₁ →
      ∃ c₂ ∈ ctx.C₀, c₁ ≠ c₂ ∧ (edgeInducedGraph G ctx.S ctx.hS.1).Adj c₁ c₂ := fun _ _ c₁ hc1' _ => by
    rw [ctx.hC_eq] at hc1'; simp only [Finset.mem_insert, Finset.mem_singleton] at hc1'
    rcases hc1' with rfl | rfl | rfl
    · exact ⟨ctx.q, ctx.q_mem, ctx.hpq, ctx.hpqH⟩
    · exact ⟨ctx.p, ctx.p_mem, ctx.hpq.symm, ctx.hpqH.symm⟩
    · exact ⟨ctx.q, ctx.q_mem, ctx.hqr.symm, ctx.hqrH.symm⟩
  have hd1 : 1 ≤ (G.neighborFinset d ∩ ctx.C₀).card := by
    by_contra h0; have := u4_p3_rule_P3 ctx hdU (by omega); omega
  have ha1 : 1 ≤ (G.neighborFinset a ∩ ctx.C₀).card := by
    by_contra h0
    exact quad_cx0_kill_d7 ctx.hdeg7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI hC0_edge
      haU hdU had hn_ad (by omega) (by omega) (by omega) hd1
  have hb1 : 1 ≤ (G.neighborFinset b ∩ ctx.C₀).card := by
    by_contra h0
    exact quad_cx0_kill_d7 ctx.hdeg7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI hC0_edge
      hbU hdU hbd hn_bd (by omega) (by omega) (by omega) hd1
  have hC_card : ctx.C₀.card ≤ 3 := by
    rw [ctx.hC_eq]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
  have dab : ∀ y ∈ ctx.C₀, G.Adj a y → ¬G.Adj b y := fun y hy h1 h2 =>
    c0_pair_disjoint_nbrs_d7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI haU hbU hdU hab had hbd
      hn_ad hn_bd hy h1 h2 (by omega) (by omega) (by omega)
  by_cases hc2 : (G.neighborFinset c ∩ ctx.C₀).card = 2
  · have hHc2 : 2 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset c ∩ ctx.I₀).card := by omega
    have dac : ∀ y ∈ ctx.C₀, G.Adj a y → ¬G.Adj c y := fun y hy ha hc =>
      c0_pair_disjoint_nbrs_d7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI hcU haU hdU hac.symm hcd had
        hn_cd hn_ad hy hc ha hHc2 (by omega) (by omega)
    have dbc : ∀ y ∈ ctx.C₀, G.Adj b y → ¬G.Adj c y := fun y hy hb hc =>
      c0_pair_disjoint_nbrs_d7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI hcU hbU hdU hbc.symm hcd hbd
        hn_cd hn_bd hy hc hb hHc2 (by omega) (by omega)
    have hda : Disjoint (G.neighborFinset a ∩ ctx.C₀) (G.neighborFinset b ∩ ctx.C₀) :=
      Finset.disjoint_left.mpr fun w hwa hwb => dab w (Finset.mem_inter.mp hwa).2
        ((G.mem_neighborFinset a w).mp (Finset.mem_inter.mp hwa).1)
        ((G.mem_neighborFinset b w).mp (Finset.mem_inter.mp hwb).1)
    have hdc : Disjoint ((G.neighborFinset a ∩ ctx.C₀) ∪ (G.neighborFinset b ∩ ctx.C₀)) (G.neighborFinset c ∩ ctx.C₀) :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_left.mpr fun w hwa hwc => dac w (Finset.mem_inter.mp hwa).2
          ((G.mem_neighborFinset a w).mp (Finset.mem_inter.mp hwa).1)
          ((G.mem_neighborFinset c w).mp (Finset.mem_inter.mp hwc).1),
        Finset.disjoint_left.mpr fun w hwb hwc => dbc w (Finset.mem_inter.mp hwb).2
          ((G.mem_neighborFinset b w).mp (Finset.mem_inter.mp hwb).1)
          ((G.mem_neighborFinset c w).mp (Finset.mem_inter.mp hwc).1)⟩
    have hsub : (G.neighborFinset a ∩ ctx.C₀) ∪ (G.neighborFinset b ∩ ctx.C₀) ∪ (G.neighborFinset c ∩ ctx.C₀) ⊆ ctx.C₀ :=
      fun w hw => by
        rcases Finset.mem_union.mp hw with h1 | h2
        · rcases Finset.mem_union.mp h1 with h3 | h4
          · exact (Finset.mem_inter.mp h3).2
          · exact (Finset.mem_inter.mp h4).2
        · exact (Finset.mem_inter.mp h2).2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdc, Finset.card_union_of_disjoint hda] at hle
    omega
  · have hHc3 : 3 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset c ∩ ctx.I₀).card := by omega
    have dad : ∀ y ∈ ctx.C₀, G.Adj a y → ¬G.Adj d y := fun y hy ha hd =>
      c0_pair_disjoint_nbrs_d7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI haU hdU hcU had hac hcd.symm
        hn_ac (fun z => hn_cd z.symm) hy ha hd (by omega) (by omega) hHc3
    have dbd : ∀ y ∈ ctx.C₀, G.Adj b y → ¬G.Adj d y := fun y hy hb hd =>
      c0_pair_disjoint_nbrs_d7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI hbU hdU hcU hbd hbc hcd.symm
        hn_bc (fun z => hn_cd z.symm) hy hb hd (by omega) (by omega) hHc3
    by_cases hc1 : 1 ≤ (G.neighborFinset c ∩ ctx.C₀).card
    · have dac : ∀ y ∈ ctx.C₀, G.Adj a y → ¬G.Adj c y := fun y hy ha hc =>
        c0_pair_disjoint_nbrs_d7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI haU hcU hdU hac had hcd
          hn_ad hn_cd hy ha hc (by omega) hHc3 (by omega)
      have dbc : ∀ y ∈ ctx.C₀, G.Adj b y → ¬G.Adj c y := fun y hy hb hc =>
        c0_pair_disjoint_nbrs_d7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI hbU hcU hdU hbc hbd hcd
          hn_bd hn_cd hy hb hc (by omega) hHc3 (by omega)
      have dcd : ∀ y ∈ ctx.C₀, G.Adj c y → ¬G.Adj d y := fun y hy hc hd =>
        c0_pair_disjoint_nbrs_d7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI hcU hdU haU hcd hac.symm had.symm
          (fun z => hn_ac z.symm) (fun z => hn_ad z.symm) hy hc hd (by omega) (by omega) (by omega)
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
            ⟨Finset.disjoint_union_left.mpr ⟨hdisj dad, hdisj dbd⟩, hdisj dcd⟩),
          Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj dac, hdisj dbc⟩),
          Finset.card_union_of_disjoint (hdisj dab)] at hle
      omega
    · obtain ⟨ca, hcaC, haa⟩ := exists_c0_nbr_of_cx_pos_d7 ha1
      obtain ⟨cb, hcbC, hbb⟩ := exists_c0_nbr_of_cx_pos_d7 hb1
      obtain ⟨cd', hcdC, hdd⟩ := exists_c0_nbr_of_cx_pos_d7 hd1
      have hcab : ca ≠ cb := fun h => dab ca hcaC haa (h ▸ hbb)
      have hcad : ca ≠ cd' := fun h => dad ca hcaC haa (h ▸ hdd)
      have hcbd : cb ≠ cd' := fun h => dbd cb hcbC hbb (h ▸ hdd)
      rw [ctx.hC_eq] at hcaC hcbC hcdC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcaC hcbC hcdC
      rcases hcaC with rfl | rfl | rfl <;> rcases hcbC with hb_eq | hb_eq | hb_eq <;> rcases hcdC with hd_eq | hd_eq | hd_eq
      all_goals first
        | exact absurd hb_eq.symm hcab | exact absurd hd_eq.symm hcad | exact absurd (hb_eq.trans hd_eq.symm) hcbd
        | exact k2_edge_pqc_c6 ctx haU hbU hdU hab had hbd he_ab hn_bd ctx.p_mem ctx.q_mem ctx.hpq ctx.hpqH
            haa (hd_eq ▸ hdd) (by omega) (by omega)
        | exact k2_edge_pqc_c6 ctx haU hbU hdU hab had hbd he_ab hn_bd ctx.r_mem ctx.q_mem ctx.hqr.symm ctx.hqrH.symm
            haa (hd_eq ▸ hdd) (by omega) (by omega)
        | exact k2_edge_pqc_c6 ctx haU hbU hdU hab had hbd he_ab hn_bd ctx.q_mem ctx.p_mem ctx.hpq.symm ctx.hpqH.symm
            haa (hd_eq ▸ hdd) (by omega) (by omega)
        | exact k2_edge_pqc_c6 ctx haU hbU hdU hab had hbd he_ab hn_bd ctx.q_mem ctx.r_mem ctx.hqr ctx.hqrH
            haa (hd_eq ▸ hdd) (by omega) (by omega)
        | exact k2_edge_pqc_c6 ctx hbU haU hdU hab.symm hbd had he_ab.symm hn_ad ctx.q_mem ctx.p_mem ctx.hpq.symm ctx.hpqH.symm
            (hb_eq ▸ hbb) (hd_eq ▸ hdd) (by omega) (by omega)
        | exact k2_edge_pqc_c6 ctx hbU haU hdU hab.symm hbd had he_ab.symm hn_ad ctx.q_mem ctx.r_mem ctx.hqr ctx.hqrH
            (hb_eq ▸ hbb) (hd_eq ▸ hdd) (by omega) (by omega)

end LD7
