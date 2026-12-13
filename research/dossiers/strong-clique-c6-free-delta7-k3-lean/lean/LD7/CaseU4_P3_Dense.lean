/-
  `LD7/CaseU4_P3_Dense.lean`: Barrier 5 (`U4P3Ctx`, `Δ = 7`, `H[C₀] ≅ P₃`) closures for
  the four dense 4-vertex graphs (`K₃ + K₁`, `K₁,₃`, `C₄`, `paw`).
-/

import LD7.CaseU4_P3_Sparse

namespace LD7

open scoped Classical
open SimpleGraph CCKP43 LD3 LD8

/-- Closure of `G[U] ≅ K₃ + K₁` inside `U4P3Ctx` (`Δ = 7`). -/
theorem u4_p3_k3_k1_d7 {V : Type*} [Fintype V] {G : SimpleGraph V} (ctx : U4P3Ctx G)
    {a b c d : V} (hU : ctx.U = {a, b, c, d})
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (he_ab : G.Adj a b) (he_ac : G.Adj a c) (he_bc : G.Adj b c)
    (hn_ad : ¬G.Adj a d) (hn_bd : ¬G.Adj b d) (hn_cd : ¬G.Adj c d) : False := by
  let H := edgeInducedGraph G ctx.S ctx.hS.1
  have haU : a ∈ ctx.U := hU ▸ by simp
  have hbU : b ∈ ctx.U := hU ▸ by simp
  have hcU : c ∈ ctx.U := hU ▸ by simp
  have hdU : d ∈ ctx.U := hU ▸ by simp
  have heGU : (G.induce (ctx.U : Set V)).edgeFinset.card = 3 := by
    have he := quad_edge_formula_ld8 G hU hab hac had hbc hbd hcd
    rw [if_pos he_ab, if_pos he_ac, if_neg hn_ad, if_pos he_bc, if_neg hn_bd, if_neg hn_cd] at he; omega
  have hes : ctx.ex a + ctx.ex b + ctx.ex c + ctx.ex d ≤ 1 := by
    have h1 := ctx.h_ex_sum; rw [heGU, sum_quad_eq_ld8 ctx.ex hU hab hac had hbc hbd hcd] at h1
    omega
  have hda : (G.neighborFinset a ∩ ctx.U).card = 2 := by rw [degIn_quad_a_d7 G hU hab hac had hbc hbd hcd, if_pos he_ab, if_pos he_ac, if_neg hn_ad]
  have hdb : (G.neighborFinset b ∩ ctx.U).card = 2 := by rw [degIn_quad_b_d7 G hU hab hac had hbc hbd hcd, if_pos he_ab, if_pos he_bc, if_neg hn_bd]
  have hdc : (G.neighborFinset c ∩ ctx.U).card = 2 := by rw [degIn_quad_c_d7 G hU hab hac had hbc hbd hcd, if_pos he_ac, if_pos he_bc, if_neg hn_cd]
  have hdd : (G.neighborFinset d ∩ ctx.U).card = 0 := by rw [degIn_quad_d_d7 G hU hab hac had hbc hbd hcd, if_neg hn_ad, if_neg hn_bd, if_neg hn_cd]
  have hHa_lb : 5 ≤ (H.neighborFinset a ∩ ctx.I₀).card + (G.neighborFinset a ∩ ctx.C₀).card + ctx.ex a := by
    have h1 := ctx.h_acct a haU; have h2 := (ctx.hrx_le a haU).1; dsimp only [H] at h1 ⊢; omega
  have hHb_lb : 5 ≤ (H.neighborFinset b ∩ ctx.I₀).card + (G.neighborFinset b ∩ ctx.C₀).card + ctx.ex b := by
    have h1 := ctx.h_acct b hbU; have h2 := (ctx.hrx_le b hbU).1; dsimp only [H] at h1 ⊢; omega
  have hHc_lb : 5 ≤ (H.neighborFinset c ∩ ctx.I₀).card + (G.neighborFinset c ∩ ctx.C₀).card + ctx.ex c := by
    have h1 := ctx.h_acct c hcU; have h2 := (ctx.hrx_le c hcU).1; dsimp only [H] at h1 ⊢; omega
  have hHd_lb : 7 ≤ (H.neighborFinset d ∩ ctx.I₀).card + (G.neighborFinset d ∩ ctx.C₀).card + ctx.ex d := by
    have h1 := ctx.h_acct d hdU; have h2 := (ctx.hrx_le d hdU).1; dsimp only [H] at h1 ⊢; omega
  dsimp only [H] at hHa_lb hHb_lb hHc_lb hHd_lb
  have hHd3 : 3 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset d ∩ ctx.I₀).card := by have := ctx.hcx_le d hdU; omega
  have kill_ordered : ∀ {x y z : V}, x ∈ ctx.U → y ∈ ctx.U → z ∈ ctx.U → x ≠ y → x ≠ z → y ≠ z →
      x ≠ d → y ≠ d → z ≠ d → G.Adj x z → G.Adj z y → ¬G.Adj x d → ¬G.Adj y d →
      ctx.ex x = 0 → ctx.ex y = 0 →
      5 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset x ∩ ctx.I₀).card + (G.neighborFinset x ∩ ctx.C₀).card + ctx.ex x →
      5 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset y ∩ ctx.I₀).card + (G.neighborFinset y ∩ ctx.C₀).card + ctx.ex y →
      False :=
    fun {x y z} hxU' hyU' hzU' hxy hxz hyz hxd hyd hzd exz ezy nxd nyd hex hey hx_lb hy_lb => by
      have hx2 : 2 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset x ∩ ctx.I₀).card := by
        have := ctx.hcx_le x hxU'; omega
      have hy2 : 2 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset y ∩ ctx.I₀).card := by
        have := ctx.hcx_le y hyU'; omega
      have hcx_le2 : (G.neighborFinset x ∩ ctx.C₀).card ≤ 2 := by
        by_contra hgt
        have hcx3 : (G.neighborFinset x ∩ ctx.C₀).card = 3 := by have := ctx.hcx_le x hxU'; omega
        have hd1 : 1 ≤ (G.neighborFinset d ∩ ctx.C₀).card := by
          have := (u4_p3_rule_P1 ctx hxU' hdU hxd nxd hcx3 hx2 (by omega)).1; omega
        obtain ⟨c₀, hc0C, hdc0⟩ := exists_c0_nbr_of_cx_pos_d7 hd1
        have hxC := adj_all_C0_of_cx3_d7 ctx hcx3 c₀ hc0C
        have huI : ∀ u ∈ ctx.U, u ∉ ctx.I₀ := fun u hu h => Finset.disjoint_left.mp ctx.disj_UI hu h
        have hw1 : 1 ≤ (G.neighborFinset y ∩ G.neighborFinset d ∩ ctx.I₀).card := by
          rcases inter_ge_of_nonadj_ld8 ctx.hC6 ctx.hS hyd nyd (huI y hyU') (huI d hdU) with h | h <;> omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hw1
        have hw' := Finset.mem_inter.mp hw; have hwyd := Finset.mem_inter.mp hw'.1
        have hUC : ∀ u ∈ ctx.U, ∀ c' ∈ ctx.C₀, u ≠ c' := fun u hu c' hc' h => Finset.disjoint_left.mp ctx.hdisj_UC hu (h ▸ hc')
        have hUI : ∀ u ∈ ctx.U, ∀ v ∈ ctx.I₀, u ≠ v := fun u hu v hv h => Finset.disjoint_left.mp ctx.disj_UI hu (h ▸ hv)
        have hCI : ∀ c' ∈ ctx.C₀, ∀ v ∈ ctx.I₀, c' ≠ v := fun c' hc' v hv h => Finset.disjoint_left.mp ctx.disj_CI hc' (h ▸ hv)
        exact false_of_six_cycle_ld8 ctx.hC6 x z y w d c₀
          hxz hxy (hUI x hxU' w hw'.2) hxd (hUC x hxU' c₀ hc0C)
          hyz.symm (hUI z hzU' w hw'.2) hzd (hUC z hzU' c₀ hc0C)
          (hUI y hyU' w hw'.2) hyd (hUC y hyU' c₀ hc0C)
          (hUI d hdU w hw'.2).symm (hCI c₀ hc0C w hw'.2).symm (hUC d hdU c₀ hc0C)
          exz ezy ((G.mem_neighborFinset y w).mp hwyd.1)
          ((G.mem_neighborFinset d w).mp hwyd.2).symm hdc0 hxC.symm
      exact u4_p3_rule_M1 ctx hdU hxU' hzU' hyU' hxd.symm hzd.symm hyd.symm hxz hxy hyz.symm
        exz ezy (fun w => nxd w.symm) (fun w => nyd w.symm) hHd3 (by omega) hy2
  by_cases hea0 : ctx.ex a = 0
  · by_cases heb0 : ctx.ex b = 0
    · exact kill_ordered haU hbU hcU hab hac hbc had hbd hcd he_ac he_bc.symm hn_ad hn_bd hea0 heb0 hHa_lb hHb_lb
    · exact kill_ordered haU hcU hbU hac hab hbc.symm had hcd hbd he_ab he_bc hn_ad hn_cd hea0 (by omega) hHa_lb hHc_lb
  · exact kill_ordered hbU hcU haU hbc hab.symm hac.symm hbd hcd had he_ab.symm he_ac hn_bd hn_cd
      (by omega) (by omega) hHb_lb hHc_lb

/-- Closure of `G[U] ≅ K₁,₃` inside `U4P3Ctx` (`Δ = 7`). -/
theorem u4_p3_k13_d7 {V : Type*} [Fintype V] {G : SimpleGraph V} (ctx : U4P3Ctx G)
    {a b c d : V} (hU : ctx.U = {a, b, c, d})
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (he_ab : G.Adj a b) (he_ac : G.Adj a c) (he_ad : G.Adj a d)
    (hn_bc : ¬G.Adj b c) (hn_bd : ¬G.Adj b d) (hn_cd : ¬G.Adj c d) : False := by
  let H := edgeInducedGraph G ctx.S ctx.hS.1
  have haU : a ∈ ctx.U := hU ▸ by simp
  have hbU : b ∈ ctx.U := hU ▸ by simp
  have hcU : c ∈ ctx.U := hU ▸ by simp
  have hdU : d ∈ ctx.U := hU ▸ by simp
  have heGU : (G.induce (ctx.U : Set V)).edgeFinset.card = 3 := by
    have he := quad_edge_formula_ld8 G hU hab hac had hbc hbd hcd
    rw [if_pos he_ab, if_pos he_ac, if_pos he_ad, if_neg hn_bc, if_neg hn_bd, if_neg hn_cd] at he; omega
  have hes : ctx.ex a + ctx.ex b + ctx.ex c + ctx.ex d ≤ 1 := by
    have h1 := ctx.h_ex_sum; rw [heGU, sum_quad_eq_ld8 ctx.ex hU hab hac had hbc hbd hcd] at h1
    omega
  have hdb : (G.neighborFinset b ∩ ctx.U).card = 1 := by rw [degIn_quad_b_d7 G hU hab hac had hbc hbd hcd, if_pos he_ab, if_neg hn_bc, if_neg hn_bd]
  have hdc : (G.neighborFinset c ∩ ctx.U).card = 1 := by rw [degIn_quad_c_d7 G hU hab hac had hbc hbd hcd, if_pos he_ac, if_neg hn_bc, if_neg hn_cd]
  have hdd : (G.neighborFinset d ∩ ctx.U).card = 1 := by rw [degIn_quad_d_d7 G hU hab hac had hbc hbd hcd, if_pos he_ad, if_neg hn_bd, if_neg hn_cd]
  have hHb_lb : 6 ≤ (H.neighborFinset b ∩ ctx.I₀).card + (G.neighborFinset b ∩ ctx.C₀).card + ctx.ex b := by
    have h1 := ctx.h_acct b hbU; have h2 := (ctx.hrx_le b hbU).1; dsimp only [H] at h1 ⊢; omega
  have hHc_lb : 6 ≤ (H.neighborFinset c ∩ ctx.I₀).card + (G.neighborFinset c ∩ ctx.C₀).card + ctx.ex c := by
    have h1 := ctx.h_acct c hcU; have h2 := (ctx.hrx_le c hcU).1; dsimp only [H] at h1 ⊢; omega
  have hHd_lb : 6 ≤ (H.neighborFinset d ∩ ctx.I₀).card + (G.neighborFinset d ∩ ctx.C₀).card + ctx.ex d := by
    have h1 := ctx.h_acct d hdU; have h2 := (ctx.hrx_le d hdU).1; dsimp only [H] at h1 ⊢; omega
  dsimp only [H] at hHb_lb hHc_lb hHd_lb
  have := ctx.hcx_le b hbU; have := ctx.hcx_le c hcU; have := ctx.hcx_le d hdU
  by_cases heb0 : ctx.ex b = 0
  · by_cases hec0 : ctx.ex c = 0
    · exact u4_p3_rule_M1 ctx hbU hcU haU hdU hbc hab.symm hbd hac.symm hcd had
        he_ac.symm he_ad hn_bc hn_bd (by omega) (by omega) (by omega)
    · exact u4_p3_rule_M1 ctx hbU hdU haU hcU hbd hab.symm hbc had.symm hcd.symm hac
        he_ad.symm he_ac hn_bd hn_bc (by omega) (by omega) (by omega)
  · exact u4_p3_rule_M1 ctx hcU hdU haU hbU hcd hac.symm hbc.symm had.symm hbd.symm hab
      he_ad.symm he_ab hn_cd (fun z => hn_bc z.symm) (by omega) (by omega) (by omega)

/-- Closure of `G[U] ≅ C₄` inside `U4P3Ctx` (`Δ = 7`). -/
theorem u4_p3_c4_d7 {V : Type*} [Fintype V] {G : SimpleGraph V} (ctx : U4P3Ctx G)
    {a b c d : V} (hU : ctx.U = {a, b, c, d})
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (he_ab : G.Adj a b) (he_bc : G.Adj b c) (he_cd : G.Adj c d) (he_ad : G.Adj a d)
    (hn_ac : ¬G.Adj a c) (hn_bd : ¬G.Adj b d) : False := by
  let H := edgeInducedGraph G ctx.S ctx.hS.1
  have haU : a ∈ ctx.U := hU ▸ by simp
  have hbU : b ∈ ctx.U := hU ▸ by simp
  have hcU : c ∈ ctx.U := hU ▸ by simp
  have hdU : d ∈ ctx.U := hU ▸ by simp
  have heGU : (G.induce (ctx.U : Set V)).edgeFinset.card = 4 := by
    have he := quad_edge_formula_ld8 G hU hab hac had hbc hbd hcd
    rw [if_pos he_ab, if_neg hn_ac, if_pos he_ad, if_pos he_bc, if_neg hn_bd, if_pos he_cd] at he; omega
  have hes : ctx.ex a + ctx.ex b + ctx.ex c + ctx.ex d = 0 := by
    have h1 := ctx.h_ex_sum; rw [heGU, sum_quad_eq_ld8 ctx.ex hU hab hac had hbc hbd hcd] at h1
    omega
  have hda : (G.neighborFinset a ∩ ctx.U).card = 2 := by rw [degIn_quad_a_d7 G hU hab hac had hbc hbd hcd, if_pos he_ab, if_neg hn_ac, if_pos he_ad]
  have hdb : (G.neighborFinset b ∩ ctx.U).card = 2 := by rw [degIn_quad_b_d7 G hU hab hac had hbc hbd hcd, if_pos he_ab, if_pos he_bc, if_neg hn_bd]
  have hdc : (G.neighborFinset c ∩ ctx.U).card = 2 := by rw [degIn_quad_c_d7 G hU hab hac had hbc hbd hcd, if_neg hn_ac, if_pos he_bc, if_pos he_cd]
  have hdd : (G.neighborFinset d ∩ ctx.U).card = 2 := by rw [degIn_quad_d_d7 G hU hab hac had hbc hbd hcd, if_pos he_ad, if_neg hn_bd, if_pos he_cd]
  have hHa_lb : 5 ≤ (H.neighborFinset a ∩ ctx.I₀).card + (G.neighborFinset a ∩ ctx.C₀).card := by
    have h1 := ctx.h_acct a haU; have h2 := (ctx.hrx_le a haU).1; dsimp only [H] at h1 ⊢; omega
  have hHb_lb : 5 ≤ (H.neighborFinset b ∩ ctx.I₀).card + (G.neighborFinset b ∩ ctx.C₀).card := by
    have h1 := ctx.h_acct b hbU; have h2 := (ctx.hrx_le b hbU).1; dsimp only [H] at h1 ⊢; omega
  have hHc_lb : 5 ≤ (H.neighborFinset c ∩ ctx.I₀).card + (G.neighborFinset c ∩ ctx.C₀).card := by
    have h1 := ctx.h_acct c hcU; have h2 := (ctx.hrx_le c hcU).1; dsimp only [H] at h1 ⊢; omega
  have hHd_lb : 5 ≤ (H.neighborFinset d ∩ ctx.I₀).card + (G.neighborFinset d ∩ ctx.C₀).card := by
    have h1 := ctx.h_acct d hdU; have h2 := (ctx.hrx_le d hdU).1; dsimp only [H] at h1 ⊢; omega
  dsimp only [H] at hHa_lb hHb_lb hHc_lb hHd_lb
  have := ctx.hcx_le a haU; have := ctx.hcx_le b hbU; have := ctx.hcx_le c hcU; have := ctx.hcx_le d hdU
  have hca_le2 : (G.neighborFinset a ∩ ctx.C₀).card ≤ 2 → (G.neighborFinset c ∩ ctx.C₀).card ≤ 2 → False := fun hca hcc =>
    u4_p4_diag23_contra ctx.hC6 ctx.hS ctx.disj_UI haU hbU hcU hdU hab hac had hbc hbd hcd
      he_ab he_cd hn_ac hn_bd (by omega) (by omega) (by omega) (by omega)
  have hbd_kill : (G.neighborFinset b ∩ ctx.C₀).card ≤ 2 → (G.neighborFinset d ∩ ctx.C₀).card ≤ 2 → False := fun hcb hcd' =>
    u4_p4_diag23_contra ctx.hC6 ctx.hS ctx.disj_UI hbU hcU hdU haU hbc hbd hab.symm hcd hac.symm had.symm
      he_bc he_ad.symm hn_bd (fun z => hn_ac z.symm) (by omega) (by omega) (by omega) (by omega)
  by_cases hca3 : (G.neighborFinset a ∩ ctx.C₀).card = 3
  · have hcb0 : (G.neighborFinset b ∩ ctx.C₀).card = 0 := by
      by_contra h0; exact u4_p3_p4_adj3_c6 ctx haU hdU hcU hbU had hac hab hcd.symm hbd.symm hbc.symm
        he_ad he_cd.symm he_bc.symm hca3 (by omega)
    have hcd0 : (G.neighborFinset d ∩ ctx.C₀).card = 0 := by
      by_contra h0; exact u4_p3_p4_adj3_c6 ctx haU hbU hcU hdU hab hac had hbc hbd hcd
        he_ab he_bc he_cd hca3 (by omega)
    exact hbd_kill (by omega) (by omega)
  · by_cases hcc3 : (G.neighborFinset c ∩ ctx.C₀).card = 3
    · have hcb0 : (G.neighborFinset b ∩ ctx.C₀).card = 0 := by
        by_contra h0; exact u4_p3_p4_adj3_c6 ctx hcU hdU haU hbU hcd hac.symm hbc.symm had.symm hbd.symm hab
          he_cd he_ad.symm he_ab hcc3 (by omega)
      have hcd0 : (G.neighborFinset d ∩ ctx.C₀).card = 0 := by
        by_contra h0; exact u4_p3_p4_adj3_c6 ctx hcU hbU haU hdU hbc.symm hac.symm hcd hab.symm hbd had
          he_bc.symm he_ab.symm he_ad hcc3 (by omega)
      exact hbd_kill (by omega) (by omega)
    · exact hca_le2 (by omega) (by omega)

/-- Closure of `G[U] ≅ paw` inside `U4P3Ctx` (`Δ = 7`). -/
theorem u4_p3_paw_d7 {V : Type*} [Fintype V] {G : SimpleGraph V} (ctx : U4P3Ctx G)
    {a b c d : V} (hU : ctx.U = {a, b, c, d})
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (he_ab : G.Adj a b) (he_ac : G.Adj a c) (he_bc : G.Adj b c) (he_ad : G.Adj a d)
    (hn_bd : ¬G.Adj b d) (hn_cd : ¬G.Adj c d) : False := by
  let H := edgeInducedGraph G ctx.S ctx.hS.1
  have haU : a ∈ ctx.U := hU ▸ by simp
  have hbU : b ∈ ctx.U := hU ▸ by simp
  have hcU : c ∈ ctx.U := hU ▸ by simp
  have hdU : d ∈ ctx.U := hU ▸ by simp
  have heGU : (G.induce (ctx.U : Set V)).edgeFinset.card = 4 := by
    have he := quad_edge_formula_ld8 G hU hab hac had hbc hbd hcd
    rw [if_pos he_ab, if_pos he_ac, if_pos he_ad, if_pos he_bc, if_neg hn_bd, if_neg hn_cd] at he; omega
  have hes : ctx.ex a + ctx.ex b + ctx.ex c + ctx.ex d = 0 := by
    have h1 := ctx.h_ex_sum; rw [heGU, sum_quad_eq_ld8 ctx.ex hU hab hac had hbc hbd hcd] at h1
    omega
  have hdb : (G.neighborFinset b ∩ ctx.U).card = 2 := by rw [degIn_quad_b_d7 G hU hab hac had hbc hbd hcd, if_pos he_ab, if_pos he_bc, if_neg hn_bd]
  have hdc : (G.neighborFinset c ∩ ctx.U).card = 2 := by rw [degIn_quad_c_d7 G hU hab hac had hbc hbd hcd, if_pos he_ac, if_pos he_bc, if_neg hn_cd]
  have hdd : (G.neighborFinset d ∩ ctx.U).card = 1 := by rw [degIn_quad_d_d7 G hU hab hac had hbc hbd hcd, if_pos he_ad, if_neg hn_bd, if_neg hn_cd]
  have hHb_lb : 5 ≤ (H.neighborFinset b ∩ ctx.I₀).card + (G.neighborFinset b ∩ ctx.C₀).card := by
    have h1 := ctx.h_acct b hbU; have h2 := (ctx.hrx_le b hbU).1; dsimp only [H] at h1 ⊢; omega
  have hHc_lb : 5 ≤ (H.neighborFinset c ∩ ctx.I₀).card + (G.neighborFinset c ∩ ctx.C₀).card := by
    have h1 := ctx.h_acct c hcU; have h2 := (ctx.hrx_le c hcU).1; dsimp only [H] at h1 ⊢; omega
  have hHd_lb : 6 ≤ (H.neighborFinset d ∩ ctx.I₀).card + (G.neighborFinset d ∩ ctx.C₀).card := by
    have h1 := ctx.h_acct d hdU; have h2 := (ctx.hrx_le d hdU).1; dsimp only [H] at h1 ⊢; omega
  dsimp only [H] at hHb_lb hHc_lb hHd_lb
  have := ctx.hcx_le b hbU; have := ctx.hcx_le c hcU; have := ctx.hcx_le d hdU
  have hHd3 : 3 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset d ∩ ctx.I₀).card := by omega
  have hHb3 : (G.neighborFinset b ∩ ctx.C₀).card = 3 := by
    by_contra hne
    exact u4_p3_rule_M1 ctx hdU hbU haU hcU hbd.symm had.symm hcd.symm hab.symm hbc hac
      he_ab.symm he_ac (fun z => hn_bd z.symm) (fun z => hn_cd z.symm) hHd3 (by omega) (by omega)
  have hHc3 : (G.neighborFinset c ∩ ctx.C₀).card = 3 := by
    by_contra hne
    exact u4_p3_rule_M1 ctx hdU hcU haU hbU hcd.symm had.symm hbd.symm hac.symm hbc.symm hab
      he_ac.symm he_ab (fun z => hn_cd z.symm) (fun z => hn_bd z.symm) hHd3 (by omega) (by omega)
  have hdq : G.Adj d ctx.q := (u4_p3_rule_P1 ctx hbU hdU hbd hn_bd hHb3 (by omega) (by omega)).2
  have hCc := adj_all_C0_of_cx3_d7 ctx hHc3
  have hUC : ∀ u ∈ ctx.U, ∀ c' ∈ ctx.C₀, u ≠ c' := fun u hu c' hc' h => Finset.disjoint_left.mp ctx.hdisj_UC hu (h ▸ hc')
  have hHG := edgeInducedGraph_le G ctx.S ctx.hS.1
  exact false_of_six_cycle_ld8 ctx.hC6 b a d ctx.q ctx.p c
    hab.symm hbd (hUC b hbU ctx.q ctx.q_mem) (hUC b hbU ctx.p ctx.p_mem) hbc
    had (hUC a haU ctx.q ctx.q_mem) (hUC a haU ctx.p ctx.p_mem) hac
    (hUC d hdU ctx.q ctx.q_mem) (hUC d hdU ctx.p ctx.p_mem) hcd.symm
    ctx.hpq.symm (hUC c hcU ctx.q ctx.q_mem).symm (hUC c hcU ctx.p ctx.p_mem).symm
    he_ab.symm he_ad hdq (hHG ctx.hpqH).symm (hCc ctx.p ctx.p_mem).symm he_bc.symm

end LD7