/-
  `LD7/CaseU4_4K1_D7.lean`: Barrier 5 (`|U| = 4`, `Δ = 7`) closure for `G[U] ≅ 4K₁`
  across all `eC₀ ≤ 2` (`C₀ = ∅`, `C₀ = {p, q}` with `H.Adj p q`, and `U4P3Ctx`).
-/

import LD7.CaseU4_Helpers_D7

namespace LD7

open scoped Classical
open SimpleGraph CCKP43 LD3 LD8

private lemma all_nonadj_of_quad_d7 {V : Type*} {G : SimpleGraph V} {U : Finset V} {a b c d : V}
    (hU : U = {a, b, c, d})
    (hn_ab : ¬G.Adj a b) (hn_ac : ¬G.Adj a c) (hn_ad : ¬G.Adj a d)
    (hn_bc : ¬G.Adj b c) (hn_bd : ¬G.Adj b d) (hn_cd : ¬G.Adj c d) :
    ∀ x ∈ U, ∀ y ∈ U, ¬G.Adj x y := fun x hx y hy hadj => by
  rw [hU] at hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with h | h | h | h <;> rw [h] at hadj <;> rcases hy with k | k | k | k <;> rw [k] at hadj
  all_goals first
    | exact G.loopless.irrefl _ hadj
    | exact hn_ab hadj | exact hn_ab hadj.symm
    | exact hn_ac hadj | exact hn_ac hadj.symm
    | exact hn_ad hadj | exact hn_ad hadj.symm
    | exact hn_bc hadj | exact hn_bc hadj.symm
    | exact hn_bd hadj | exact hn_bd hadj.symm
    | exact hn_cd hadj | exact hn_cd hadj.symm

private lemma u4_4k1_cx_le2_core_d7 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hdeg7 : ∀ v : V, G.degree v ≤ 7) (hC6 : IsC6Free G) {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U C₀ I₀ : Finset V} (hU_C : Disjoint U C₀) (hU_I : Disjoint U I₀) (hC_I : Disjoint C₀ I₀)
    {a b c d : V} (hU : U = {a, b, c, d})
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hn_all : ∀ x ∈ U, ∀ y ∈ U, ¬G.Adj x y) (hC_card : C₀.card ≤ 3)
    (hC0_edge : ∀ y ∈ U, ∀ c₁ ∈ C₀, G.Adj y c₁ → ∃ c₂ ∈ C₀, c₁ ≠ c₂ ∧ (edgeInducedGraph G S hS.1).Adj c₁ c₂)
    {ex : V → ℕ}
    (hcx_le2 : ∀ x ∈ U, (G.neighborFinset x ∩ C₀).card ≤ 2)
    (hex_le2 : ∀ x ∈ U, ex x ≤ 2)
    (hrx_le : ∀ x ∈ U, ((G.neighborFinset x \ (edgeInducedGraph G S hS.1).neighborFinset x) ∩ I₀).card ≤ ex x)
    (hH_lb : ∀ x ∈ U, 7 ≤ ((edgeInducedGraph G S hS.1).neighborFinset x ∩ I₀).card +
      (G.neighborFinset x ∩ C₀).card + ex x)
    (hex_sum : ex a + ex b + ex c + ex d ≤ 4) : False := by
  let H := edgeInducedGraph G S hS.1
  have haU : a ∈ U := hU ▸ by simp
  have hbU : b ∈ U := hU ▸ by simp
  have hcU : c ∈ U := hU ▸ by simp
  have hdU : d ∈ U := hU ▸ by simp
  have hH3 : ∀ x ∈ U, 3 ≤ (H.neighborFinset x ∩ I₀).card := fun x hx => by
    have h1 := hcx_le2 x hx; have h2 := hex_le2 x hx; have h3 := hH_lb x hx
    dsimp only [H]; omega
  have hdisj_c0 : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∀ c₀ ∈ C₀, G.Adj u c₀ → ¬G.Adj v c₀ := by
    intro u hu v hv huv c₀ hc0 huc hvc
    have hw_ex : ∃ w ∈ U, w ≠ u ∧ w ≠ v := by
      have hx_pos : 0 < ((U.erase u).erase v).card := by
        have hv1 : v ∈ U.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
        rw [Finset.card_erase_of_mem hv1, Finset.card_erase_of_mem hu, hU,
          Finset.card_insert_of_notMem (by simp [hab, hac, had]),
          Finset.card_insert_of_notMem (by simp [hbc, hbd]),
          Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]; decide
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hx_pos
      exact ⟨w, Finset.erase_subset _ _ (Finset.erase_subset _ _ hw),
        (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1, (Finset.mem_erase.mp hw).1⟩
    obtain ⟨w, hwU, hwu, hwv⟩ := hw_ex
    exact c0_pair_disjoint_nbrs_d7 hC6 hS hU_C hU_I hC_I hu hv hwU huv hwu.symm hwv.symm
      (hn_all u hu w hwU) (hn_all v hv w hwU) hc0 huc hvc
      ((hH3 u hu).trans' (by decide)) (hH3 v hv) (hH3 w hwU)
  have hcx_sum : (G.neighborFinset a ∩ C₀).card + (G.neighborFinset b ∩ C₀).card +
      (G.neighborFinset c ∩ C₀).card + (G.neighborFinset d ∩ C₀).card ≤ 3 :=
    (sum_cx_le_card_of_disjoint_d7 G hU hab hac had hbc hbd hcd hdisj_c0).trans hC_card
  have h_kill_cx0 : ∀ x y : V, x ∈ U → y ∈ U → x ≠ y →
      (G.neighborFinset x ∩ C₀).card = 0 → ex x ≤ 1 → 1 ≤ (G.neighborFinset y ∩ C₀).card → False := by
    intro x y hxU hyU hxy hcx0 hex1 hcy1
    have h1 := hH_lb x hxU
    have hx6 : 6 ≤ (H.neighborFinset x ∩ I₀).card := by dsimp only [H] at h1 ⊢; omega
    exact quad_cx0_kill_d7 hdeg7 hC6 hS hU_C hU_I hC_I hC0_edge hxU hyU hxy (hn_all x hxU y hyU)
      hcx0 hx6 (hH3 y hyU) hcy1
  have h_sym_step : ∀ {x₁ x₂ x₃ x₄ : V}, x₁ ∈ U → x₂ ∈ U → x₃ ∈ U → x₄ ∈ U →
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₁ ≠ x₄ → x₂ ≠ x₃ → x₂ ≠ x₄ → x₃ ≠ x₄ →
      (G.neighborFinset x₁ ∩ C₀).card = 0 →
      (G.neighborFinset x₁ ∩ C₀).card + (G.neighborFinset x₂ ∩ C₀).card +
        (G.neighborFinset x₃ ∩ C₀).card + (G.neighborFinset x₄ ∩ C₀).card ≤ 3 →
      ex x₁ + ex x₂ + ex x₃ + ex x₄ ≤ 4 → False := by
    intro x₁ x₂ x₃ x₄ hx1 hx2 hx3 hx4 h12 h13 h14 h23 h24 h34 hcx1 hcs hses
    by_cases hc_all0 : (G.neighborFinset x₂ ∩ C₀).card = 0 ∧ (G.neighborFinset x₃ ∩ C₀).card = 0 ∧
        (G.neighborFinset x₄ ∩ C₀).card = 0
    · rcases hc_all0 with ⟨hc2, hc3, hc4⟩
      have h5 : ∀ z ∈ U, (G.neighborFinset z ∩ C₀).card = 0 → 5 ≤ (H.neighborFinset z ∩ I₀).card := by
        intro z hz hcz; have hl := hH_lb z hz; have he := hex_le2 z hz; dsimp only [H] at hl ⊢; omega
      have ha5 := h5 x₁ hx1 hcx1; have hb5 := h5 x₂ hx2 hc2; have hc5 := h5 x₃ hx3 hc3; have hd5 := h5 x₄ hx4 hc4
      by_cases h1 : ex x₁ + ex x₂ + ex x₃ ≤ 3
      · exact three_indep_arith_d7 hC6 hS hU_I hrx_le hH_lb hx1 hx2 hx3 h12 h13 h23
          (hn_all x₁ hx1 x₂ hx2) (hn_all x₂ hx2 x₃ hx3) (hn_all x₁ hx1 x₃ hx3) ha5 hb5 hc5 (by omega)
      · exact three_indep_arith_d7 hC6 hS hU_I hrx_le hH_lb hx2 hx3 hx4 h23 h24 h34
          (hn_all x₂ hx2 x₃ hx3) (hn_all x₃ hx3 x₄ hx4) (hn_all x₂ hx2 x₄ hx4) hb5 hc5 hd5 (by omega)
    · have hex1_eq2 : ex x₁ = 2 := by
        by_contra hlt
        have hex1_le : ex x₁ ≤ 1 := Nat.lt_succ_iff.mp (lt_of_le_of_ne (hex_le2 x₁ hx1) hlt)
        by_cases h2 : 1 ≤ (G.neighborFinset x₂ ∩ C₀).card
        · exact h_kill_cx0 x₁ x₂ hx1 hx2 h12 hcx1 hex1_le h2
        · by_cases h3 : 1 ≤ (G.neighborFinset x₃ ∩ C₀).card
          · exact h_kill_cx0 x₁ x₃ hx1 hx3 h13 hcx1 hex1_le h3
          · by_cases h4 : 1 ≤ (G.neighborFinset x₄ ∩ C₀).card
            · exact h_kill_cx0 x₁ x₄ hx1 hx4 h14 hcx1 hex1_le h4
            · exact hc_all0 ⟨by omega, by omega, by omega⟩
      have h5_of : ∀ z ∈ U, (G.neighborFinset z ∩ C₀).card + ex z ≤ 2 → 5 ≤ (H.neighborFinset z ∩ I₀).card :=
        fun z hz hle => by have hl := hH_lb z hz; dsimp only [H] at hl ⊢; omega
      have h5_1 : 5 ≤ (H.neighborFinset x₁ ∩ I₀).card := h5_of x₁ hx1 (by omega)
      have kill_two : ∀ {u v w₁ w₂ : V}, u ∈ U → v ∈ U → w₁ ∈ U → w₂ ∈ U →
          u ≠ v → u ≠ w₁ → u ≠ w₂ → v ≠ w₁ → v ≠ w₂ → w₁ ≠ w₂ →
          (G.neighborFinset u ∩ C₀).card = 0 → ex u = 2 → (G.neighborFinset v ∩ C₀).card = 0 →
          1 ≤ (G.neighborFinset w₁ ∩ C₀).card → 1 ≤ (G.neighborFinset w₂ ∩ C₀).card →
          (G.neighborFinset w₁ ∩ C₀).card + (G.neighborFinset w₂ ∩ C₀).card ≤ 3 →
          ex u + ex v + ex w₁ + ex w₂ ≤ 4 → False :=
        fun {u v w₁ w₂} hu hv hw1 hw2 huv huw1 huw2 hvw1 hvw2 hw12 hcu heu hcv hcw1 hcw2 hsumw hesum_w => by
          have hev2 : ex v = 2 := by
            by_contra hlt; exact h_kill_cx0 v w₁ hv hw1 hvw1 hcv (by have := hex_le2 v hv; omega) hcw1
          have h5u := h5_of u hu (by omega)
          have h5w1 := h5_of w₁ hw1 (by have := hcx_le2 w₁ hw1; omega)
          have h5w2 := h5_of w₂ hw2 (by have := hcx_le2 w₂ hw2; omega)
          exact three_indep_arith_d7 hC6 hS hU_I hrx_le hH_lb hw1 hw2 hu hw12 huw1.symm huw2.symm
            (hn_all w₁ hw1 w₂ hw2) (hn_all w₂ hw2 u hu) (hn_all w₁ hw1 u hu) h5w1 h5w2 h5u (by omega)
      by_cases h20 : (G.neighborFinset x₂ ∩ C₀).card = 0
      · by_cases h30 : (G.neighborFinset x₃ ∩ C₀).card = 0
        · have h4pos : 1 ≤ (G.neighborFinset x₄ ∩ C₀).card := by by_contra h; exact hc_all0 ⟨h20, h30, by omega⟩
          have he2 : ex x₂ = 2 := by by_contra h; exact h_kill_cx0 x₂ x₄ hx2 hx4 h24 h20 (by have := hex_le2 x₂ hx2; omega) h4pos
          have he3 : ex x₃ = 2 := by by_contra h; exact h_kill_cx0 x₃ x₄ hx3 hx4 h34 h30 (by have := hex_le2 x₃ hx3; omega) h4pos
          omega
        · by_cases h40 : (G.neighborFinset x₄ ∩ C₀).card = 0
          · have he2 : ex x₂ = 2 := by by_contra h; exact h_kill_cx0 x₂ x₃ hx2 hx3 h23 h20 (by have := hex_le2 x₂ hx2; omega) (by omega)
            have he4 : ex x₄ = 2 := by by_contra h; exact h_kill_cx0 x₄ x₃ hx4 hx3 h34.symm h40 (by have := hex_le2 x₄ hx4; omega) (by omega)
            omega
          · exact kill_two hx1 hx2 hx3 hx4 h12 h13 h14 h23 h24 h34 hcx1 hex1_eq2 h20 (by omega) (by omega) (by omega) hses
      · by_cases h30 : (G.neighborFinset x₃ ∩ C₀).card = 0
        · by_cases h40 : (G.neighborFinset x₄ ∩ C₀).card = 0
          · have he3 : ex x₃ = 2 := by by_contra h; exact h_kill_cx0 x₃ x₂ hx3 hx2 h23.symm h30 (by have := hex_le2 x₃ hx3; omega) (by omega)
            have he4 : ex x₄ = 2 := by by_contra h; exact h_kill_cx0 x₄ x₂ hx4 hx2 h24.symm h40 (by have := hex_le2 x₄ hx4; omega) (by omega)
            omega
          · exact kill_two hx1 hx3 hx2 hx4 h13 h12 h14 h23.symm h34 h24 hcx1 hex1_eq2 h30 (by omega) (by omega) (by omega) (by omega)
        · by_cases h40 : (G.neighborFinset x₄ ∩ C₀).card = 0
          · exact kill_two hx1 hx4 hx2 hx3 h14 h12 h13 h24.symm h34.symm h23 hcx1 hex1_eq2 h40 (by omega) (by omega) (by omega) (by omega)
          · by_cases he2_2 : ex x₂ = 2
            · exact three_indep_arith_d7 hC6 hS hU_I hrx_le hH_lb hx3 hx4 hx1 h34 h13.symm h14.symm
                (hn_all x₃ hx3 x₄ hx4) (hn_all x₄ hx4 x₁ hx1) (hn_all x₃ hx3 x₁ hx1)
                (h5_of x₃ hx3 (by omega)) (h5_of x₄ hx4 (by omega)) h5_1 (by omega)
            · by_cases he3_2 : ex x₃ = 2
              · exact three_indep_arith_d7 hC6 hS hU_I hrx_le hH_lb hx2 hx4 hx1 h24 h12.symm h14.symm
                  (hn_all x₂ hx2 x₄ hx4) (hn_all x₄ hx4 x₁ hx1) (hn_all x₂ hx2 x₁ hx1)
                  (h5_of x₂ hx2 (by omega)) (h5_of x₄ hx4 (by omega)) h5_1 (by omega)
              · by_cases he4_2 : ex x₄ = 2
                · exact three_indep_arith_d7 hC6 hS hU_I hrx_le hH_lb hx2 hx3 hx1 h23 h12.symm h13.symm
                    (hn_all x₂ hx2 x₃ hx3) (hn_all x₃ hx3 x₁ hx1) (hn_all x₂ hx2 x₁ hx1)
                    (h5_of x₂ hx2 (by omega)) (h5_of x₃ hx3 (by omega)) h5_1 (by omega)
                · exact three_indep_arith_d7 hC6 hS hU_I hrx_le hH_lb hx2 hx3 hx4 h23 h24 h34
                    (hn_all x₂ hx2 x₃ hx3) (hn_all x₃ hx3 x₄ hx4) (hn_all x₂ hx2 x₄ hx4)
                    (h5_of x₂ hx2 (by have := hex_le2 x₂ hx2; omega))
                    (h5_of x₃ hx3 (by have := hex_le2 x₃ hx3; omega))
                    (h5_of x₄ hx4 (by have := hex_le2 x₄ hx4; omega)) (by omega)
  by_cases ha0 : (G.neighborFinset a ∩ C₀).card = 0
  · exact h_sym_step haU hbU hcU hdU hab hac had hbc hbd hcd ha0 hcx_sum hex_sum
  · by_cases hb0 : (G.neighborFinset b ∩ C₀).card = 0
    · exact h_sym_step hbU haU hcU hdU hab.symm hbc hbd hac had hcd hb0 (by omega) (by omega)
    · by_cases hc0 : (G.neighborFinset c ∩ C₀).card = 0
      · exact h_sym_step hcU haU hbU hdU hac.symm hbc.symm hcd hab had hbd hc0 (by omega) (by omega)
      · exact h_sym_step hdU haU hbU hcU had.symm hbd.symm hcd.symm hab hac hbc (by omega) (by omega) (by omega)

/-- Closure of `G[U] ≅ 4K₁` inside `U4P3Ctx` (`eC₀ = 2`, `Δ = 7`). -/
theorem u4_4k1_p3_d7 {V : Type*} [Fintype V] {G : SimpleGraph V} (ctx : U4P3Ctx G)
    {a b c d : V} (hU : ctx.U = {a, b, c, d})
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hn_ab : ¬G.Adj a b) (hn_ac : ¬G.Adj a c) (hn_ad : ¬G.Adj a d)
    (hn_bc : ¬G.Adj b c) (hn_bd : ¬G.Adj b d) (hn_cd : ¬G.Adj c d) : False := by
  let H := edgeInducedGraph G ctx.S ctx.hS.1
  have haU : a ∈ ctx.U := hU ▸ by simp
  have hbU : b ∈ ctx.U := hU ▸ by simp
  have hcU : c ∈ ctx.U := hU ▸ by simp
  have hdU : d ∈ ctx.U := hU ▸ by simp
  have hn_all := all_nonadj_of_quad_d7 hU hn_ab hn_ac hn_ad hn_bc hn_bd hn_cd
  have hdx0 : ∀ x ∈ ctx.U, (G.neighborFinset x ∩ ctx.U).card = 0 := fun x hx =>
    Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun y hy =>
      let hy' := Finset.mem_inter.mp hy; hn_all x hx y hy'.2 ((G.mem_neighborFinset x y).mp hy'.1))
  have hH_lb : ∀ x ∈ ctx.U, 7 ≤ (H.neighborFinset x ∩ ctx.I₀).card +
      (G.neighborFinset x ∩ ctx.C₀).card + ctx.ex x := fun x hx => by
    have h1 := ctx.h_acct x hx; have h2 := hdx0 x hx; have h3 := (ctx.hrx_le x hx).1; dsimp only [H]; omega
  have hrx_le : ∀ x ∈ ctx.U, ((G.neighborFinset x \ H.neighborFinset x) ∩ ctx.I₀).card ≤ ctx.ex x :=
    fun x hx => by have := (ctx.hrx_le x hx).2; dsimp only [H]; omega
  have hex_sum : ctx.ex a + ctx.ex b + ctx.ex c + ctx.ex d ≤ 4 := by
    have h1 := ctx.h_ex_sum; rw [sum_quad_eq_ld8 ctx.ex hU hab hac had hbc hbd hcd] at h1; omega
  have hC_card : ctx.C₀.card ≤ 3 := by
    rw [ctx.hC_eq]; exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
  have hC0_edge : ∀ y ∈ ctx.U, ∀ c₁ ∈ ctx.C₀, G.Adj y c₁ →
      ∃ c₂ ∈ ctx.C₀, c₁ ≠ c₂ ∧ H.Adj c₁ c₂ := fun _ _ c₁ hc1 _ => by
    rw [ctx.hC_eq] at hc1; simp only [Finset.mem_insert, Finset.mem_singleton] at hc1
    rcases hc1 with rfl | rfl | rfl
    · exact ⟨ctx.q, ctx.q_mem, ctx.hpq, ctx.hpqH⟩
    · exact ⟨ctx.p, ctx.p_mem, ctx.hpq.symm, ctx.hpqH.symm⟩
    · exact ⟨ctx.q, ctx.q_mem, ctx.hqr.symm, ctx.hqrH.symm⟩
  have kill_ex3 : ∀ {v₁ v₂ v₃ : V}, v₁ ∈ ctx.U → v₂ ∈ ctx.U → v₃ ∈ ctx.U →
      v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ → ctx.ex v₁ + ctx.ex v₂ + ctx.ex v₃ ≤ 1 → False :=
    fun {v₁ v₂ v₃} hv1 hv2 hv3 h12 h13 h23 hes => by
      have no_cx3 : ∀ {x y z : V}, x ∈ ctx.U → y ∈ ctx.U → z ∈ ctx.U → x ≠ y → x ≠ z → y ≠ z →
          (G.neighborFinset x ∩ ctx.C₀).card = 3 → ctx.ex x ≤ 1 → ctx.ex y ≤ 1 → ctx.ex z ≤ 1 → False :=
        fun {x y z} hx hy hz hxy hxz hyz hcx3 hex hey hez => by
          have hx3 : 3 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset x ∩ ctx.I₀).card := by
            have := hH_lb x hx; dsimp only [H] at this; omega
          have hy2 : 2 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset y ∩ ctx.I₀).card := by
            have h1 := hH_lb y hy; have h2 := ctx.hcx_le y hy; dsimp only [H] at h1; omega
          have hz2 : 2 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset z ∩ ctx.I₀).card := by
            have h1 := hH_lb z hz; have h2 := ctx.hcx_le z hz; dsimp only [H] at h1; omega
          have ry := u4_p3_rule_P1 ctx hx hy hxy (hn_all x hx y hy) hcx3 (by omega) hy2
          have rz := u4_p3_rule_P1 ctx hx hz hxz (hn_all x hx z hz) hcx3 (by omega) hz2
          have hy3 : 3 ≤ (H.neighborFinset y ∩ ctx.I₀).card := by
            have := hH_lb y hy; dsimp only [H] at this ⊢; omega
          have hz3 : 3 ≤ (H.neighborFinset z ∩ ctx.I₀).card := by
            have := hH_lb z hz; dsimp only [H] at this ⊢; omega
          exact c0_pair_disjoint_nbrs_d7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI
            hy hz hx hyz hxy.symm hxz.symm (hn_all y hy x hx) (hn_all z hz x hx) ctx.q_mem ry.2 rz.2
            (by dsimp only [H] at hy3; omega) (by dsimp only [H] at hz3; exact hz3) hx3
      have hc1 : (G.neighborFinset v₁ ∩ ctx.C₀).card ≤ 2 := by
        by_contra h; exact no_cx3 hv1 hv2 hv3 h12 h13 h23 (by have := ctx.hcx_le v₁ hv1; omega) (by omega) (by omega) (by omega)
      have hc2 : (G.neighborFinset v₂ ∩ ctx.C₀).card ≤ 2 := by
        by_contra h; exact no_cx3 hv2 hv1 hv3 h12.symm h23 h13 (by have := ctx.hcx_le v₂ hv2; omega) (by omega) (by omega) (by omega)
      have hc3 : (G.neighborFinset v₃ ∩ ctx.C₀).card ≤ 2 := by
        by_contra h; exact no_cx3 hv3 hv1 hv2 h13.symm h23.symm h12 (by have := ctx.hcx_le v₃ hv3; omega) (by omega) (by omega) (by omega)
      exact triple_4k1_le1_kill_d7 ctx.hdeg7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI
        hC0_edge hn_all hrx_le hH_lb hv1 hv2 hv3 h12 h13 h23 hc1 hc2 hc3 hes hC_card
  have hex_le2 : ∀ x ∈ ctx.U, ctx.ex x ≤ 2 := fun x hx => by
    by_contra hgt
    have hx' : x ∈ ({a, b, c, d} : Finset V) := hU ▸ hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl | rfl | rfl
    · exact kill_ex3 hbU hcU hdU hbc hbd hcd (by omega)
    · exact kill_ex3 haU hcU hdU hac had hcd (by omega)
    · exact kill_ex3 haU hbU hdU hab had hbd (by omega)
    · exact kill_ex3 haU hbU hcU hab hac hbc (by omega)
  have hcx_le2 : ∀ x ∈ ctx.U, (G.neighborFinset x ∩ ctx.C₀).card ≤ 2 := fun x hx => by
    by_contra hgt
    have hcx3 : (G.neighborFinset x ∩ ctx.C₀).card = 3 := by have := ctx.hcx_le x hx; omega
    have hH2 : ∀ z ∈ ctx.U, 2 ≤ (H.neighborFinset z ∩ ctx.I₀).card := fun z hz => by
      have h1 := hH_lb z hz; have h2 := ctx.hcx_le z hz; have h3 := hex_le2 z hz; dsimp only [H] at h1 ⊢; omega
    have h_other : ∀ y ∈ ctx.U, y ≠ x → (G.neighborFinset y ∩ ctx.C₀).card = 1 ∧ G.Adj y ctx.q :=
      fun y hy hyx => u4_p3_rule_P1 ctx hx hy hyx.symm (hn_all x hx y hy) hcx3
        (by have := hH2 x hx; dsimp only [H] at this; exact this)
        (by have := hH2 y hy; dsimp only [H] at this; exact this)
    have hH3_o : ∀ y ∈ ctx.U, y ≠ x → 3 ≤ (H.neighborFinset y ∩ ctx.I₀).card := fun y hy hyx => by
      have hcy := (h_other y hy hyx).1; have hl := hH_lb y hy; have he := hex_le2 y hy; dsimp only [H] at hl ⊢; omega
    have hx' : x ∈ ({a, b, c, d} : Finset V) := hU ▸ hx
    have get3 : ∃ v₁ v₂ v₃, v₁ ∈ ctx.U ∧ v₂ ∈ ctx.U ∧ v₃ ∈ ctx.U ∧
        v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧ v₁ ≠ x ∧ v₂ ≠ x ∧ v₃ ≠ x := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
      rcases hx' with rfl | rfl | rfl | rfl
      · exact ⟨b, c, d, hbU, hcU, hdU, hbc, hbd, hcd, hab.symm, hac.symm, had.symm⟩
      · exact ⟨a, c, d, haU, hcU, hdU, hac, had, hcd, hab, hbc.symm, hbd.symm⟩
      · exact ⟨a, b, d, haU, hbU, hdU, hab, had, hbd, hac, hbc, hcd.symm⟩
      · exact ⟨a, b, c, haU, hbU, hcU, hab, hac, hbc, had, hbd, hcd⟩
    obtain ⟨v₁, v₂, v₃, hv1, hv2, hv3, h12, h13, h23, h1x, h2x, h3x⟩ := get3
    exact c0_pair_disjoint_nbrs_d7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI
      hv1 hv2 hv3 h12 h13 h23 (hn_all v₁ hv1 v₃ hv3) (hn_all v₂ hv2 v₃ hv3) ctx.q_mem
      (h_other v₁ hv1 h1x).2 (h_other v₂ hv2 h2x).2
      (by have := hH3_o v₁ hv1 h1x; dsimp only [H] at this; omega)
      (by have := hH3_o v₂ hv2 h2x; dsimp only [H] at this; exact this)
      (by have := hH3_o v₃ hv3 h3x; dsimp only [H] at this; exact this)
  exact u4_4k1_cx_le2_core_d7 ctx.hdeg7 ctx.hC6 ctx.hS ctx.hdisj_UC ctx.disj_UI ctx.disj_CI
    hU hab hac had hbc hbd hcd hn_all hC_card hC0_edge hcx_le2 hex_le2 hrx_le hH_lb hex_sum

/-- Closure of `G[U] ≅ 4K₁` when `eC₀ ≤ 1` (`C₀.card ≤ 2`, `∑ ex ≤ 3`). -/
theorem u4_4k1_eC0_le1_d7 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hdeg7 : ∀ v : V, G.degree v ≤ 7) (hC6 : IsC6Free G) {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U C₀ I₀ : Finset V} (hU_C : Disjoint U C₀) (hU_I : Disjoint U I₀) (hC_I : Disjoint C₀ I₀)
    (hC_le2 : C₀.card ≤ 2)
    (hC0_edge : ∀ y ∈ U, ∀ c₁ ∈ C₀, G.Adj y c₁ → ∃ c₂ ∈ C₀, c₁ ≠ c₂ ∧ (edgeInducedGraph G S hS.1).Adj c₁ c₂)
    {a b c d : V} (hU : U = {a, b, c, d})
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hn_ab : ¬G.Adj a b) (hn_ac : ¬G.Adj a c) (hn_ad : ¬G.Adj a d)
    (hn_bc : ¬G.Adj b c) (hn_bd : ¬G.Adj b d) (hn_cd : ¬G.Adj c d)
    {ex rxC₀ : V → ℕ}
    (hrx_le : ∀ x ∈ U, rxC₀ x ≤ (G.neighborFinset x ∩ C₀).card ∧
      rxC₀ x + ((G.neighborFinset x \ (edgeInducedGraph G S hS.1).neighborFinset x) ∩ I₀).card ≤ ex x)
    (h_acct : ∀ x ∈ U, ((edgeInducedGraph G S hS.1).neighborFinset x ∩ I₀).card +
      (G.neighborFinset x ∩ U).card + (G.neighborFinset x ∩ C₀).card + ex x = 7 + rxC₀ x)
    (hex_sum : ex a + ex b + ex c + ex d ≤ 3) : False := by
  let H := edgeInducedGraph G S hS.1
  have haU : a ∈ U := hU ▸ by simp
  have hbU : b ∈ U := hU ▸ by simp
  have hcU : c ∈ U := hU ▸ by simp
  have hdU : d ∈ U := hU ▸ by simp
  have hn_all := all_nonadj_of_quad_d7 hU hn_ab hn_ac hn_ad hn_bc hn_bd hn_cd
  have hdx0 : ∀ x ∈ U, (G.neighborFinset x ∩ U).card = 0 := fun x hx =>
    Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun y hy =>
      let hy' := Finset.mem_inter.mp hy; hn_all x hx y hy'.2 ((G.mem_neighborFinset x y).mp hy'.1))
  have hcx_le2 : ∀ x ∈ U, (G.neighborFinset x ∩ C₀).card ≤ 2 := fun x _ =>
    (Finset.card_le_card Finset.inter_subset_right).trans hC_le2
  have hH_lb : ∀ x ∈ U, 7 ≤ (H.neighborFinset x ∩ I₀).card + (G.neighborFinset x ∩ C₀).card + ex x :=
    fun x hx => by have h1 := h_acct x hx; have h2 := hdx0 x hx; have h3 := (hrx_le x hx).1; dsimp only [H]; omega
  have hrx_I : ∀ x ∈ U, ((G.neighborFinset x \ H.neighborFinset x) ∩ I₀).card ≤ ex x :=
    fun x hx => by have := (hrx_le x hx).2; dsimp only [H]; omega
  have hex_le2 : ∀ x ∈ U, ex x ≤ 2 := fun x hx => by
    by_contra hgt
    have run_triple : ∀ {v₁ v₂ v₃ : V}, v₁ ∈ U → v₂ ∈ U → v₃ ∈ U →
        v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ → ex v₁ + ex v₂ + ex v₃ = 0 → False :=
      fun {v₁ v₂ v₃} hv1 hv2 hv3 h12 h13 h23 hes =>
        triple_4k1_le1_kill_d7 hdeg7 hC6 hS hU_C hU_I hC_I hC0_edge hn_all hrx_I hH_lb
          hv1 hv2 hv3 h12 h13 h23 (hcx_le2 v₁ hv1) (hcx_le2 v₂ hv2) (hcx_le2 v₃ hv3) (by omega) (by omega)
    have hx' : x ∈ ({a, b, c, d} : Finset V) := hU ▸ hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl | rfl | rfl
    · exact run_triple hbU hcU hdU hbc hbd hcd (by omega)
    · exact run_triple haU hcU hdU hac had hcd (by omega)
    · exact run_triple haU hbU hdU hab had hbd (by omega)
    · exact run_triple haU hbU hcU hab hac hbc (by omega)
  exact u4_4k1_cx_le2_core_d7 hdeg7 hC6 hS hU_C hU_I hC_I hU hab hac had hbc hbd hcd
    hn_all (by omega) hC0_edge hcx_le2 hex_le2 hrx_I hH_lb (by omega)

end LD7
