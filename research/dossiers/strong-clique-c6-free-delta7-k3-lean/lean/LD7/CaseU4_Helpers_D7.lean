/-
  `LD7/CaseU4_Helpers_D7.lean`: Shared `C₀`-disjointness (`Rule P2`), `cx=0` degree-bound
  (`Rule P6`), and independent-triple (`u4_three_indep_sum`) helpers for Barrier 5 (`|U| = 4`, `Δ = 7`).
-/

import LD7.CaseU4_P3_Rules

namespace LD7

open scoped Classical
open SimpleGraph CCKP43 LD3 LD8

lemma c0_pair_disjoint_nbrs_d7 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hC6 : IsC6Free G) {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U C₀ I₀ : Finset V} (hU_C : Disjoint U C₀) (hU_I : Disjoint U I₀) (hC_I : Disjoint C₀ I₀)
    {u₁ u₂ v : V} (hu1 : u₁ ∈ U) (hu2 : u₂ ∈ U) (hv : v ∈ U)
    (h12 : u₁ ≠ u₂) (h1v : u₁ ≠ v) (h2v : u₂ ≠ v)
    (hn1v : ¬G.Adj u₁ v) (hn2v : ¬G.Adj u₂ v)
    {c₀ : V} (hc0 : c₀ ∈ C₀) (hc1 : G.Adj u₁ c₀) (hc2 : G.Adj u₂ c₀)
    (hH1 : 2 ≤ ((edgeInducedGraph G S hS.1).neighborFinset u₁ ∩ I₀).card)
    (hH2 : 3 ≤ ((edgeInducedGraph G S hS.1).neighborFinset u₂ ∩ I₀).card)
    (hHv : 3 ≤ ((edgeInducedGraph G S hS.1).neighborFinset v ∩ I₀).card) : False := by
  have huI : ∀ u ∈ U, u ∉ I₀ := fun u hu h => Finset.disjoint_left.mp hU_I hu h
  have h1v_pos : 1 ≤ (G.neighborFinset u₁ ∩ G.neighborFinset v ∩ I₀).card := by
    rcases inter_ge_of_nonadj_ld8 hC6 hS h1v hn1v (huI u₁ hu1) (huI v hv) with h | h <;> omega
  have h2v_pos : 2 ≤ (G.neighborFinset u₂ ∩ G.neighborFinset v ∩ I₀).card := by
    rcases inter_ge_of_nonadj_ld8 hC6 hS h2v hn2v (huI u₂ hu2) (huI v hv) with h | h <;> omega
  exact u4_c0_shared_pair_c6 hC6 hU_C hU_I hC_I hu1 hu2 hv h12 h1v h2v hc0 hc1 hc2 h1v_pos h2v_pos

lemma sum_cx_le_card_of_disjoint_d7 {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U C₀ : Finset V} {a b c d : V} (hU : U = {a, b, c, d})
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hpair : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∀ c₀ ∈ C₀, G.Adj u c₀ → ¬G.Adj v c₀) :
    (G.neighborFinset a ∩ C₀).card + (G.neighborFinset b ∩ C₀).card +
      (G.neighborFinset c ∩ C₀).card + (G.neighborFinset d ∩ C₀).card ≤ C₀.card := by
  have hdisj : ∀ {u v : V}, u ∈ U → v ∈ U → u ≠ v →
      Disjoint (G.neighborFinset u ∩ C₀) (G.neighborFinset v ∩ C₀) := fun {u v} hu hv huv =>
    Finset.disjoint_left.mpr fun c₀ hcu hcv =>
      hpair u hu v hv huv c₀ (Finset.mem_inter.mp hcu).2 ((G.mem_neighborFinset u c₀).mp (Finset.mem_inter.mp hcu).1)
        ((G.mem_neighborFinset v c₀).mp (Finset.mem_inter.mp hcv).1)
  have haU : a ∈ U := hU ▸ by simp
  have hbU : b ∈ U := hU ▸ by simp
  have hcU : c ∈ U := hU ▸ by simp
  have hdU : d ∈ U := hU ▸ by simp
  have hsub : (G.neighborFinset a ∩ C₀) ∪ (G.neighborFinset b ∩ C₀) ∪
      (G.neighborFinset c ∩ C₀) ∪ (G.neighborFinset d ∩ C₀) ⊆ C₀ := fun w hw => by
    rcases Finset.mem_union.mp hw with hw1 | hwd
    · rcases Finset.mem_union.mp hw1 with hw2 | hwc
      · rcases Finset.mem_union.mp hw2 with hwa | hwb
        · exact (Finset.mem_inter.mp hwa).2
        · exact (Finset.mem_inter.mp hwb).2
      · exact (Finset.mem_inter.mp hwc).2
    · exact (Finset.mem_inter.mp hwd).2
  have hd_ab := hdisj haU hbU hab
  have hd_ab_c : Disjoint ((G.neighborFinset a ∩ C₀) ∪ (G.neighborFinset b ∩ C₀)) (G.neighborFinset c ∩ C₀) :=
    Finset.disjoint_union_left.mpr ⟨hdisj haU hcU hac, hdisj hbU hcU hbc⟩
  have hd_abc_d : Disjoint ((G.neighborFinset a ∩ C₀) ∪ (G.neighborFinset b ∩ C₀) ∪ (G.neighborFinset c ∩ C₀))
      (G.neighborFinset d ∩ C₀) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj haU hdU had, hdisj hbU hdU hbd⟩,
      hdisj hcU hdU hcd⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd_abc_d, Finset.card_union_of_disjoint hd_ab_c,
    Finset.card_union_of_disjoint hd_ab] at hcard
  exact hcard

lemma quad_cx0_kill_d7 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hdeg7 : ∀ v : V, G.degree v ≤ 7) (hC6 : IsC6Free G) {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U C₀ I₀ : Finset V} (hU_C : Disjoint U C₀) (hU_I : Disjoint U I₀) (hC_I : Disjoint C₀ I₀)
    (hC0_edge : ∀ y ∈ U, ∀ c₁ ∈ C₀, G.Adj y c₁ → ∃ c₂ ∈ C₀, c₁ ≠ c₂ ∧ (edgeInducedGraph G S hS.1).Adj c₁ c₂)
    {b d : V} (hbU : b ∈ U) (hdU : d ∈ U) (hbd : b ≠ d) (hn_bd : ¬G.Adj b d)
    (hb_cx0 : (G.neighborFinset b ∩ C₀).card = 0)
    (hb6 : 6 ≤ ((edgeInducedGraph G S hS.1).neighborFinset b ∩ I₀).card)
    (hd3 : 3 ≤ ((edgeInducedGraph G S hS.1).neighborFinset d ∩ I₀).card)
    (hd_cx1 : 1 ≤ (G.neighborFinset d ∩ C₀).card) : False := by
  obtain ⟨c₁, hc1⟩ := Finset.card_pos.mp hd_cx1
  have hc1' := Finset.mem_inter.mp hc1
  have hdc1 : G.Adj d c₁ := (G.mem_neighborFinset d c₁).mp hc1'.1
  obtain ⟨c₂, hc2C, hc12, hc12H⟩ := hC0_edge d hdU c₁ hc1'.2 hdc1
  have huI : ∀ u ∈ U, u ∉ I₀ := fun u hu h => Finset.disjoint_left.mp hU_I hu h
  have hbd2 : 2 ≤ (G.neighborFinset b ∩ G.neighborFinset d ∩ I₀).card := by
    rcases inter_ge_of_nonadj_ld8 hC6 hS hbd hn_bd (huI b hbU) (huI d hdU) with h | h <;> omega
  exact u4_c0_edge_cx0_deg_contra hdeg7 hC6 hS hU_C hU_I hC_I hc1'.2 hc2C hc12 hc12H
    hbU hdU hbd hb_cx0 hb6 hdc1 hbd2

lemma three_indep_arith_d7 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hC6 : IsC6Free G) {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U C₀ I₀ : Finset V} (hU_I : Disjoint U I₀)
    {ex : V → ℕ}
    (hrx_le : ∀ x ∈ U, ((G.neighborFinset x \ (edgeInducedGraph G S hS.1).neighborFinset x) ∩ I₀).card ≤ ex x)
    (hH_lb : ∀ x ∈ U, 7 ≤ ((edgeInducedGraph G S hS.1).neighborFinset x ∩ I₀).card +
      (G.neighborFinset x ∩ C₀).card + ex x)
    {u₁ u₂ u₃ : V} (hu1 : u₁ ∈ U) (hu2 : u₂ ∈ U) (hu3 : u₃ ∈ U)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hn12 : ¬G.Adj u₁ u₂) (hn23 : ¬G.Adj u₂ u₃) (hn13 : ¬G.Adj u₁ u₃)
    (h5_1 : 5 ≤ ((edgeInducedGraph G S hS.1).neighborFinset u₁ ∩ I₀).card)
    (h5_2 : 5 ≤ ((edgeInducedGraph G S hS.1).neighborFinset u₂ ∩ I₀).card)
    (h5_3 : 5 ≤ ((edgeInducedGraph G S hS.1).neighborFinset u₃ ∩ I₀).card)
    (hsum8 : (G.neighborFinset u₁ ∩ C₀).card + (G.neighborFinset u₂ ∩ C₀).card +
      (G.neighborFinset u₃ ∩ C₀).card + 2 * (ex u₁ + ex u₂ + ex u₃) ≤ 8) : False := by
  have lb1 := hH_lb u₁ hu1; have lb2 := hH_lb u₂ hu2; have lb3 := hH_lb u₃ hu3
  have r1 := hrx_le u₁ hu1; have r2 := hrx_le u₂ hu2; have r3 := hrx_le u₃ hu3
  exact u4_three_indep_sum hC6 hS hU_I hu1 hu2 hu3 h12 h13 h23 hn12 hn23 hn13 h5_1 h5_2 h5_3 (by omega)

lemma triple_4k1_le1_kill_d7 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hdeg7 : ∀ v : V, G.degree v ≤ 7) (hC6 : IsC6Free G) {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U C₀ I₀ : Finset V} (hU_C : Disjoint U C₀) (hU_I : Disjoint U I₀) (hC_I : Disjoint C₀ I₀)
    (hC0_edge : ∀ y ∈ U, ∀ c₁ ∈ C₀, G.Adj y c₁ → ∃ c₂ ∈ C₀, c₁ ≠ c₂ ∧ (edgeInducedGraph G S hS.1).Adj c₁ c₂)
    (hn_all : ∀ x ∈ U, ∀ y ∈ U, ¬G.Adj x y)
    {ex : V → ℕ}
    (hrx_le : ∀ x ∈ U, ((G.neighborFinset x \ (edgeInducedGraph G S hS.1).neighborFinset x) ∩ I₀).card ≤ ex x)
    (hH_lb : ∀ x ∈ U, 7 ≤ ((edgeInducedGraph G S hS.1).neighborFinset x ∩ I₀).card +
      (G.neighborFinset x ∩ C₀).card + ex x)
    {v₁ v₂ v₃ : V} (hv1 : v₁ ∈ U) (hv2 : v₂ ∈ U) (hv3 : v₃ ∈ U)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hcx_1 : (G.neighborFinset v₁ ∩ C₀).card ≤ 2)
    (hcx_2 : (G.neighborFinset v₂ ∩ C₀).card ≤ 2)
    (hcx_3 : (G.neighborFinset v₃ ∩ C₀).card ≤ 2)
    (hex_sum : ex v₁ + ex v₂ + ex v₃ ≤ 1)
    (hC_card : C₀.card ≤ 3) : False := by
  let H := edgeInducedGraph G S hS.1
  have hH4 : ∀ z, z ∈ ({v₁, v₂, v₃} : Finset V) → 4 ≤ (H.neighborFinset z ∩ I₀).card := fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz1 | hz2 | hz3
    · rw [hz1]; have := hH_lb v₁ hv1; dsimp only [H]; omega
    · rw [hz2]; have := hH_lb v₂ hv2; dsimp only [H]; omega
    · rw [hz3]; have := hH_lb v₃ hv3; dsimp only [H]; omega
  have hdisj_3 : ∀ x y z : V, x ∈ U → y ∈ U → z ∈ U → x ≠ y → x ≠ z → y ≠ z →
      3 ≤ (H.neighborFinset y ∩ I₀).card → 3 ≤ (H.neighborFinset z ∩ I₀).card →
      2 ≤ (H.neighborFinset x ∩ I₀).card →
      ∀ c₀ ∈ C₀, G.Adj x c₀ → ¬G.Adj y c₀ :=
    fun x y z hx hy hz hxy hxz hyz hy3 hz3 hx2 c₀ hc0 hxc hyc =>
      c0_pair_disjoint_nbrs_d7 hC6 hS hU_C hU_I hC_I hx hy hz hxy hxz hyz
        (hn_all x hx z hz) (hn_all y hy z hz) hc0 hxc hyc hx2 hy3 hz3
  have h4_1 : 4 ≤ (H.neighborFinset v₁ ∩ I₀).card := hH4 v₁ (by simp)
  have h4_2 : 4 ≤ (H.neighborFinset v₂ ∩ I₀).card := hH4 v₂ (by simp)
  have h4_3 : 4 ≤ (H.neighborFinset v₃ ∩ I₀).card := hH4 v₃ (by simp)
  have hdisj12 : Disjoint (G.neighborFinset v₁ ∩ C₀) (G.neighborFinset v₂ ∩ C₀) :=
    Finset.disjoint_left.mpr fun c₀ h1 h2 =>
      hdisj_3 v₁ v₂ v₃ hv1 hv2 hv3 h12 h13 h23 (by omega) (by omega) (by omega)
        c₀ (Finset.mem_inter.mp h1).2 ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp h1).1)
        ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp h2).1)
  have hdisj13 : Disjoint (G.neighborFinset v₁ ∩ C₀) (G.neighborFinset v₃ ∩ C₀) :=
    Finset.disjoint_left.mpr fun c₀ h1 h3 =>
      hdisj_3 v₁ v₃ v₂ hv1 hv3 hv2 h13 h12 h23.symm (by omega) (by omega) (by omega)
        c₀ (Finset.mem_inter.mp h1).2 ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp h1).1)
        ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp h3).1)
  have hdisj23 : Disjoint (G.neighborFinset v₂ ∩ C₀) (G.neighborFinset v₃ ∩ C₀) :=
    Finset.disjoint_left.mpr fun c₀ h2 h3 =>
      hdisj_3 v₂ v₃ v₁ hv2 hv3 hv1 h23 h12.symm h13.symm (by omega) (by omega) (by omega)
        c₀ (Finset.mem_inter.mp h2).2 ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp h2).1)
        ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp h3).1)
  have hcx3_sum : (G.neighborFinset v₁ ∩ C₀).card + (G.neighborFinset v₂ ∩ C₀).card +
      (G.neighborFinset v₃ ∩ C₀).card ≤ 3 := by
    have hsub : (G.neighborFinset v₁ ∩ C₀) ∪ (G.neighborFinset v₂ ∩ C₀) ∪ (G.neighborFinset v₃ ∩ C₀) ⊆ C₀ :=
      fun w hw => by
        rcases Finset.mem_union.mp hw with hw1 | hw3
        · rcases Finset.mem_union.mp hw1 with hw1' | hw2'
          · exact (Finset.mem_inter.mp hw1').2
          · exact (Finset.mem_inter.mp hw2').2
        · exact (Finset.mem_inter.mp hw3).2
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
      Finset.card_union_of_disjoint hdisj12] at hcard
    omega
  have check_kill : ∀ x y z : V, x ∈ U → y ∈ U → z ∈ U → x ≠ y → x ≠ z → y ≠ z →
      (G.neighborFinset x ∩ C₀).card = 2 → ex x = 1 →
      (G.neighborFinset y ∩ C₀).card + (G.neighborFinset z ∩ C₀).card ≤ 1 →
      ex y = 0 → ex z = 0 → 4 ≤ (H.neighborFinset x ∩ I₀).card → False :=
    fun x y z hx hy hz hxy hxz hyz hcxx hex heyz hey hez hx4 => by
      by_cases hy0 : (G.neighborFinset y ∩ C₀).card = 0
      · have hy6 : 6 ≤ (H.neighborFinset y ∩ I₀).card := by
          have := hH_lb y hy; dsimp only [H]; omega
        dsimp only [H] at hy6 hx4
        exact quad_cx0_kill_d7 hdeg7 hC6 hS hU_C hU_I hC_I hC0_edge hy hx hxy.symm (hn_all y hy x hx)
          hy0 hy6 (by omega) (by omega)
      · have hz0 : (G.neighborFinset z ∩ C₀).card = 0 := by omega
        have hz6 : 6 ≤ (H.neighborFinset z ∩ I₀).card := by
          have := hH_lb z hz; dsimp only [H]; omega
        dsimp only [H] at hz6 hx4
        exact quad_cx0_kill_d7 hdeg7 hC6 hS hU_C hU_I hC_I hC0_edge hz hx hxz.symm (hn_all z hz x hx)
          hz0 hz6 (by omega) (by omega)
  by_cases k1 : (G.neighborFinset v₁ ∩ C₀).card = 2 ∧ ex v₁ = 1
  · exact check_kill v₁ v₂ v₃ hv1 hv2 hv3 h12 h13 h23 k1.1 k1.2 (by omega) (by omega) (by omega) h4_1
  · by_cases k2 : (G.neighborFinset v₂ ∩ C₀).card = 2 ∧ ex v₂ = 1
    · exact check_kill v₂ v₁ v₃ hv2 hv1 hv3 h12.symm h23 h13 k2.1 k2.2 (by omega) (by omega) (by omega) h4_2
    · by_cases k3 : (G.neighborFinset v₃ ∩ C₀).card = 2 ∧ ex v₃ = 1
      · exact check_kill v₃ v₁ v₂ hv3 hv1 hv2 h13.symm h23.symm h12 k3.1 k3.2 (by omega) (by omega) (by omega) h4_3
      · have h51 : 5 ≤ (H.neighborFinset v₁ ∩ I₀).card := by have := hH_lb v₁ hv1; dsimp only [H]; omega
        have h52 : 5 ≤ (H.neighborFinset v₂ ∩ I₀).card := by have := hH_lb v₂ hv2; dsimp only [H]; omega
        have h53 : 5 ≤ (H.neighborFinset v₃ ∩ I₀).card := by have := hH_lb v₃ hv3; dsimp only [H]; omega
        exact three_indep_arith_d7 hC6 hS hU_I hrx_le hH_lb hv1 hv2 hv3 h12 h13 h23
          (hn_all v₁ hv1 v₂ hv2) (hn_all v₂ hv2 v₃ hv3) (hn_all v₁ hv1 v₃ hv3) h51 h52 h53 (by omega)

lemma adj_all_C0_of_cx3_d7 {V : Type*} [Fintype V] {G : SimpleGraph V} (ctx : U4P3Ctx G)
    {u : V} (hcx3 : (G.neighborFinset u ∩ ctx.C₀).card = 3) :
    ∀ c ∈ ctx.C₀, G.Adj u c := fun c hc => by
  by_contra hn
  have hsub : G.neighborFinset u ∩ ctx.C₀ ⊆ ctx.C₀.erase c := fun w hw =>
    Finset.mem_erase.mpr ⟨fun h => hn (h ▸ (G.mem_neighborFinset u w).mp (Finset.mem_inter.mp hw).1),
      (Finset.mem_inter.mp hw).2⟩
  have hce := Finset.card_le_card hsub
  have hc3 : ctx.C₀.card ≤ 3 := by
    rw [ctx.hC_eq]; exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
  rw [Finset.card_erase_of_mem hc] at hce; omega

lemma exists_c0_nbr_of_cx_pos_d7 {V : Type*} [Fintype V] {G : SimpleGraph V} {C₀ : Finset V} {u : V}
    (hpos : 1 ≤ (G.neighborFinset u ∩ C₀).card) : ∃ c₀ ∈ C₀, G.Adj u c₀ := by
  obtain ⟨c₀, hc0⟩ := Finset.card_pos.mp hpos
  have hc0' := Finset.mem_inter.mp hc0
  exact ⟨c₀, hc0'.2, (G.mem_neighborFinset u c₀).mp hc0'.1⟩

lemma no_cx0_deg6_when_q_hit_d7 {V : Type*} [Fintype V] {G : SimpleGraph V} (ctx : U4P3Ctx G)
    {a b : V} (haU : a ∈ ctx.U) (hbU : b ∈ ctx.U) (haq : G.Adj a ctx.q)
    (hb0 : (G.neighborFinset b ∩ ctx.C₀).card = 0)
    (hb6 : 6 ≤ ((edgeInducedGraph G ctx.S ctx.hS.1).neighborFinset b ∩ ctx.I₀).card) : False := by
  have hP3 := u4_p3_rule_P3 ctx hbU hb0
  have hq1 : 1 ≤ (G.neighborFinset ctx.q ∩ ctx.U).card := Finset.card_pos.mpr
    ⟨a, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset ctx.q a).mpr haq.symm, haU⟩⟩
  omega

/-- Any `x ≠ y ∈ U` with `G.Adj x p`, `G.Adj y r`, and `1 ≤ |G_x ∩ G_y ∩ I₀|` gives `x-p-q-r-y-z-x`. -/
lemma u4_p3_pr_opposite_c6 {V : Type*} [Fintype V] {G : SimpleGraph V} (ctx : U4P3Ctx G)
    {x y : V} (hxU : x ∈ ctx.U) (hyU : y ∈ ctx.U) (hxy : x ≠ y)
    (hxp : G.Adj x ctx.p) (hyr : G.Adj y ctx.r)
    (hz1 : 1 ≤ (G.neighborFinset x ∩ G.neighborFinset y ∩ ctx.I₀).card) : False := by
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hz1
  have hz' := Finset.mem_inter.mp hz; have hzxy := Finset.mem_inter.mp hz'.1
  have hUC : ∀ u ∈ ctx.U, ∀ c ∈ ctx.C₀, u ≠ c := fun u hu c hc h => Finset.disjoint_left.mp ctx.hdisj_UC hu (h ▸ hc)
  have hUI : ∀ u ∈ ctx.U, ∀ w ∈ ctx.I₀, u ≠ w := fun u hu w hw h => Finset.disjoint_left.mp ctx.disj_UI hu (h ▸ hw)
  have hCI : ∀ c ∈ ctx.C₀, ∀ w ∈ ctx.I₀, c ≠ w := fun c hc w hw h => Finset.disjoint_left.mp ctx.disj_CI hc (h ▸ hw)
  have hHG := edgeInducedGraph_le G ctx.S ctx.hS.1
  exact false_of_six_cycle_ld8 ctx.hC6 x ctx.p ctx.q ctx.r y z
    (hUC x hxU ctx.p ctx.p_mem) (hUC x hxU ctx.q ctx.q_mem) (hUC x hxU ctx.r ctx.r_mem) hxy (hUI x hxU z hz'.2)
    ctx.hpq ctx.hpr (hUC y hyU ctx.p ctx.p_mem).symm (hCI ctx.p ctx.p_mem z hz'.2)
    ctx.hqr (hUC y hyU ctx.q ctx.q_mem).symm (hCI ctx.q ctx.q_mem z hz'.2)
    (hUC y hyU ctx.r ctx.r_mem).symm (hCI ctx.r ctx.r_mem z hz'.2) (hUI y hyU z hz'.2)
    hxp (hHG ctx.hpqH) (hHG ctx.hqrH) hyr.symm
    ((G.mem_neighborFinset y z).mp hzxy.2) ((G.mem_neighborFinset x z).mp hzxy.1).symm

/-- `P₄` (`v₁-v₂, v₃-v₄`, `¬v₁v₃, ¬v₂v₄`) closes under `(3 ≤ |H₁|, 2 ≤ |H₂|, 3 ≤ |H₃|, 2 ≤ |H₄|)`. -/
lemma u4_p4_diag23_contra {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hC6 : IsC6Free G) {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U I₀ : Finset V} (hdisj : Disjoint U I₀)
    {v₁ v₂ v₃ v₄ : V} (hv1 : v₁ ∈ U) (hv2 : v₂ ∈ U) (hv3 : v₃ ∈ U) (hv4 : v₄ ∈ U)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (e12 : G.Adj v₁ v₂) (e34 : G.Adj v₃ v₄) (hn13 : ¬G.Adj v₁ v₃) (hn24 : ¬G.Adj v₂ v₄)
    (hH1 : 3 ≤ ((edgeInducedGraph G S hS.1).neighborFinset v₁ ∩ I₀).card)
    (hH2 : 2 ≤ ((edgeInducedGraph G S hS.1).neighborFinset v₂ ∩ I₀).card)
    (hH3 : 3 ≤ ((edgeInducedGraph G S hS.1).neighborFinset v₃ ∩ I₀).card)
    (hH4 : 2 ≤ ((edgeInducedGraph G S hS.1).neighborFinset v₄ ∩ I₀).card) : False := by
  have huI : ∀ u ∈ U, u ∉ I₀ := fun u hu h => Finset.disjoint_left.mp hdisj hu h
  have hx_ex : 2 ≤ (G.neighborFinset v₁ ∩ G.neighborFinset v₃ ∩ I₀).card := by
    rcases inter_ge_of_nonadj_ld8 hC6 hS h13 hn13 (huI v₁ hv1) (huI v₃ hv3) with h | h <;> omega
  have hz_ex : 1 ≤ (G.neighborFinset v₂ ∩ G.neighborFinset v₄ ∩ I₀).card := by
    rcases inter_ge_of_nonadj_ld8 hC6 hS h24 hn24 (huI v₂ hv2) (huI v₄ hv4) with h | h <;> omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hz_ex
  obtain ⟨x, hx, hxz⟩ := Finset.exists_mem_ne hx_ex z
  have hx' := Finset.mem_inter.mp hx; have hx13 := Finset.mem_inter.mp hx'.1
  have hz' := Finset.mem_inter.mp hz; have hz24 := Finset.mem_inter.mp hz'.1
  have hUI : ∀ u ∈ U, ∀ w ∈ I₀, u ≠ w := fun u hu w hw heq => Finset.disjoint_left.mp hdisj hu (heq ▸ hw)
  exact false_of_six_cycle_ld8 hC6 v₁ v₂ z v₄ v₃ x
    h12 (hUI v₁ hv1 z hz'.2) h14 h13 (hUI v₁ hv1 x hx'.2)
    (hUI v₂ hv2 z hz'.2) h24 h23 (hUI v₂ hv2 x hx'.2)
    (hUI v₄ hv4 z hz'.2).symm (hUI v₃ hv3 z hz'.2).symm hxz.symm
    h34.symm (hUI v₄ hv4 x hx'.2) (hUI v₃ hv3 x hx'.2)
    e12 ((G.mem_neighborFinset v₂ z).mp hz24.1) ((G.mem_neighborFinset v₄ z).mp hz24.2).symm
    e34.symm ((G.mem_neighborFinset v₃ x).mp hx13.2) ((G.mem_neighborFinset v₁ x).mp hx13.1).symm

/-- On a 4-path `v₁-v₂-v₃-v₄` in `U`, `cx v₁ = 3` forbids `1 ≤ cx v₄` via `p/q/r` 6-cycles. -/
lemma u4_p3_p4_adj3_c6 {V : Type*} [Fintype V] {G : SimpleGraph V} (ctx : U4P3Ctx G)
    {v₁ v₂ v₃ v₄ : V} (hv1 : v₁ ∈ ctx.U) (hv2 : v₂ ∈ ctx.U) (hv3 : v₃ ∈ ctx.U) (hv4 : v₄ ∈ ctx.U)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (e12 : G.Adj v₁ v₂) (e23 : G.Adj v₂ v₃) (e34 : G.Adj v₃ v₄)
    (hcx1 : (G.neighborFinset v₁ ∩ ctx.C₀).card = 3)
    (hcx4 : 1 ≤ (G.neighborFinset v₄ ∩ ctx.C₀).card) : False := by
  have h1C := adj_all_C0_of_cx3_d7 ctx hcx1
  obtain ⟨c₀, hc0C, h4c0⟩ := exists_c0_nbr_of_cx_pos_d7 hcx4
  have hUC : ∀ u ∈ ctx.U, ∀ c ∈ ctx.C₀, u ≠ c := fun u hu c hc h => Finset.disjoint_left.mp ctx.hdisj_UC hu (h ▸ hc)
  have hHG := edgeInducedGraph_le G ctx.S ctx.hS.1
  rw [ctx.hC_eq] at hc0C; simp only [Finset.mem_insert, Finset.mem_singleton] at hc0C
  rcases hc0C with rfl | rfl | rfl
  · exact false_of_six_cycle_ld8 ctx.hC6 v₁ v₂ v₃ v₄ ctx.p ctx.q
      h12 h13 h14 (hUC v₁ hv1 ctx.p ctx.p_mem) (hUC v₁ hv1 ctx.q ctx.q_mem)
      h23 h24 (hUC v₂ hv2 ctx.p ctx.p_mem) (hUC v₂ hv2 ctx.q ctx.q_mem)
      h34 (hUC v₃ hv3 ctx.p ctx.p_mem) (hUC v₃ hv3 ctx.q ctx.q_mem)
      (hUC v₄ hv4 ctx.p ctx.p_mem) (hUC v₄ hv4 ctx.q ctx.q_mem) ctx.hpq
      e12 e23 e34 h4c0 (hHG ctx.hpqH) (h1C ctx.q ctx.q_mem).symm
  · exact false_of_six_cycle_ld8 ctx.hC6 v₁ v₂ v₃ v₄ ctx.q ctx.p
      h12 h13 h14 (hUC v₁ hv1 ctx.q ctx.q_mem) (hUC v₁ hv1 ctx.p ctx.p_mem)
      h23 h24 (hUC v₂ hv2 ctx.q ctx.q_mem) (hUC v₂ hv2 ctx.p ctx.p_mem)
      h34 (hUC v₃ hv3 ctx.q ctx.q_mem) (hUC v₃ hv3 ctx.p ctx.p_mem)
      (hUC v₄ hv4 ctx.q ctx.q_mem) (hUC v₄ hv4 ctx.p ctx.p_mem) ctx.hpq.symm
      e12 e23 e34 h4c0 (hHG ctx.hpqH).symm (h1C ctx.p ctx.p_mem).symm
  · exact false_of_six_cycle_ld8 ctx.hC6 v₁ v₂ v₃ v₄ ctx.r ctx.q
      h12 h13 h14 (hUC v₁ hv1 ctx.r ctx.r_mem) (hUC v₁ hv1 ctx.q ctx.q_mem)
      h23 h24 (hUC v₂ hv2 ctx.r ctx.r_mem) (hUC v₂ hv2 ctx.q ctx.q_mem)
      h34 (hUC v₃ hv3 ctx.r ctx.r_mem) (hUC v₃ hv3 ctx.q ctx.q_mem)
      (hUC v₄ hv4 ctx.r ctx.r_mem) (hUC v₄ hv4 ctx.q ctx.q_mem) ctx.hqr.symm
      e12 e23 e34 h4c0 (hHG ctx.hqrH).symm (h1C ctx.q ctx.q_mem).symm

end LD7
