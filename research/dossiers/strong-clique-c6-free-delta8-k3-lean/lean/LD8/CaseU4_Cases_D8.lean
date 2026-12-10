/-
  `LD8/CaseU4_Cases_D8.lean`: Structural subcase eliminators (`P₄`, `2K₂`, `4K₁`)
  for Barrier 4 (`|U| = 4`, `eC₀ ≤ 2`, `8 ≤ Δ`). Does NOT import `LD10.CaseU4_K3`.
-/

import LD8.CaseU4_Tools_D8

namespace LD8

open scoped Classical
open SimpleGraph CCKP43 LD3 LD10

theorem inter_ge_of_nonadj_ld8 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hC6 : IsC6Free G) {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {I₀ : Finset V} {a b : V} (hab : a ≠ b) (hnab : ¬G.Adj a b)
    (haI : a ∉ I₀) (hbI : b ∉ I₀) :
    ((edgeInducedGraph G S hS.1).neighborFinset a ∩ I₀).card - 1 ≤
        (G.neighborFinset a ∩ G.neighborFinset b ∩ I₀).card ∨
      ((edgeInducedGraph G S hS.1).neighborFinset b ∩ I₀).card - 1 ≤
        (G.neighborFinset a ∩ G.neighborFinset b ∩ I₀).card := by
  have h := u4_inter_of_miss_le_one hC6 hS hab hnab haI hbI
  dsimp only at h
  have heq : (G.neighborFinset a ∩ I₀) ∩ (G.neighborFinset b ∩ I₀) =
      G.neighborFinset a ∩ G.neighborFinset b ∩ I₀ := by
    ext z; simp only [Finset.mem_inter]; tauto
  rw [heq] at h
  exact h

theorem sub_HG_ld8 {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S) (I₀ : Finset V) (x : V) :
    (edgeInducedGraph G S hS.1).neighborFinset x ∩ I₀ ⊆ G.neighborFinset x ∩ I₀ := fun z hz => by
  have := Finset.mem_inter.mp hz
  exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G x z).mpr
    (edgeInducedGraph_le G S hS.1 ((mem_neighborFinset (edgeInducedGraph G S hS.1) x z).mp this.1)), this.2⟩

theorem card_G_eq_H_of_ex0_ld8 {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S) (I₀ : Finset V) {x : V}
    (hrx0 : ((G.neighborFinset x \ (edgeInducedGraph G S hS.1).neighborFinset x) ∩ I₀).card = 0) :
    (G.neighborFinset x ∩ I₀).card = ((edgeInducedGraph G S hS.1).neighborFinset x ∩ I₀).card := by
  have hsub : G.neighborFinset x ∩ I₀ ⊆ (edgeInducedGraph G S hS.1).neighborFinset x ∩ I₀ := fun z hz => by
    have hz' := Finset.mem_inter.mp hz
    by_contra hnot
    have hmem : z ∈ (G.neighborFinset x \ (edgeInducedGraph G S hS.1).neighborFinset x) ∩ I₀ :=
      Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hz'.1, fun h => hnot (Finset.mem_inter.mpr ⟨h, hz'.2⟩)⟩, hz'.2⟩
    have := Finset.card_pos.mpr ⟨z, hmem⟩
    omega
  exact le_antisymm (Finset.card_le_card hsub) (Finset.card_le_card (sub_HG_ld8 hS I₀ x))

theorem inter_sdiff_lb_ld8 {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S) (I₀ : Finset V) (x y : V) :
    ((edgeInducedGraph G S hS.1).neighborFinset y ∩ I₀).card -
      (((edgeInducedGraph G S hS.1).neighborFinset y ∩ I₀) \ (G.neighborFinset x ∩ I₀)).card ≤
      (G.neighborFinset x ∩ G.neighborFinset y ∩ I₀).card := by
  have hsub : ((edgeInducedGraph G S hS.1).neighborFinset y ∩ I₀) \
      (((edgeInducedGraph G S hS.1).neighborFinset y ∩ I₀) \ (G.neighborFinset x ∩ I₀)) ⊆
      G.neighborFinset x ∩ G.neighborFinset y ∩ I₀ := fun z hz => by
    have hz' := Finset.mem_sdiff.mp hz
    have hyI := Finset.mem_inter.mp hz'.1
    have hxI : z ∈ G.neighborFinset x ∩ I₀ := by
      by_contra hn; exact hz'.2 (Finset.mem_sdiff.mpr ⟨hz'.1, hn⟩)
    have hGy := Finset.mem_inter.mp (sub_HG_ld8 hS I₀ y hz'.1)
    exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxI).1, hGy.1⟩, hyI.2⟩
  have hs1 := Finset.card_sdiff_add_card_inter ((edgeInducedGraph G S hS.1).neighborFinset y ∩ I₀)
    (((edgeInducedGraph G S hS.1).neighborFinset y ∩ I₀) \ (G.neighborFinset x ∩ I₀))
  have hle1 : (((edgeInducedGraph G S hS.1).neighborFinset y ∩ I₀) ∩
      (((edgeInducedGraph G S hS.1).neighborFinset y ∩ I₀) \ (G.neighborFinset x ∩ I₀))).card ≤
      (((edgeInducedGraph G S hS.1).neighborFinset y ∩ I₀) \ (G.neighborFinset x ∩ I₀)).card :=
    Finset.card_le_card Finset.inter_subset_right
  have hle2 := Finset.card_le_card hsub
  omega

theorem k33_pair_sum_le_ld8 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hC6 : IsC6Free G) {U I₀ : Finset V} (hU_I : Disjoint U I₀)
    {a b c : V} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (G.neighborFinset c ∩ G.neighborFinset a ∩ I₀).card +
      (G.neighborFinset c ∩ G.neighborFinset b ∩ I₀).card ≤
      (G.neighborFinset c ∩ I₀).card + 2 := by
  have hi3 := k33_free_common_le_two hC6 hU_I ha hb hc hab hac hbc
  have heq3 : (G.neighborFinset c ∩ G.neighborFinset a ∩ I₀) ∩
      (G.neighborFinset c ∩ G.neighborFinset b ∩ I₀) =
      G.neighborFinset a ∩ G.neighborFinset b ∩ G.neighborFinset c ∩ I₀ := by
    ext z; simp only [Finset.mem_inter]
    exact ⟨fun ⟨⟨⟨hc1, ha1⟩, hi⟩, ⟨⟨_, hb1⟩, _⟩⟩ => ⟨⟨⟨ha1, hb1⟩, hc1⟩, hi⟩,
      fun ⟨⟨⟨ha1, hb1⟩, hc1⟩, hi⟩ => ⟨⟨⟨hc1, ha1⟩, hi⟩, ⟨⟨hc1, hb1⟩, hi⟩⟩⟩
  have hinc := Finset.card_union_add_card_inter
    (G.neighborFinset c ∩ G.neighborFinset a ∩ I₀)
    (G.neighborFinset c ∩ G.neighborFinset b ∩ I₀)
  have hun : ((G.neighborFinset c ∩ G.neighborFinset a ∩ I₀) ∪
      (G.neighborFinset c ∩ G.neighborFinset b ∩ I₀)).card ≤ (G.neighborFinset c ∩ I₀).card := by
    refine Finset.card_le_card fun z hz => ?_
    simp only [Finset.mem_union, Finset.mem_inter] at hz ⊢
    rcases hz with ⟨⟨h1, _⟩, h2⟩ | ⟨⟨h1, _⟩, h2⟩ <;> exact ⟨h1, h2⟩
  rw [heq3] at hinc; omega

theorem u4_p4_contra {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hC6 : IsC6Free G) {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U I₀ : Finset V} (hdisj : Disjoint U I₀)
    {v₁ v₂ v₃ v₄ : V} (hv1 : v₁ ∈ U) (hv2 : v₂ ∈ U) (hv3 : v₃ ∈ U) (hv4 : v₄ ∈ U)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (e12 : G.Adj v₁ v₂) (e34 : G.Adj v₃ v₄) (hn13 : ¬G.Adj v₁ v₃) (hn24 : ¬G.Adj v₂ v₄)
    (hH1 : 4 ≤ ((edgeInducedGraph G S hS.1).neighborFinset v₁ ∩ I₀).card)
    (hH2 : 3 ≤ ((edgeInducedGraph G S hS.1).neighborFinset v₂ ∩ I₀).card)
    (hH3 : 3 ≤ ((edgeInducedGraph G S hS.1).neighborFinset v₃ ∩ I₀).card)
    (hH4 : 4 ≤ ((edgeInducedGraph G S hS.1).neighborFinset v₄ ∩ I₀).card) : False := by
  have huI : ∀ u ∈ U, u ∉ I₀ := fun u hu h => Finset.disjoint_left.mp hdisj hu h
  have hx_ex : 1 ≤ (G.neighborFinset v₁ ∩ G.neighborFinset v₃ ∩ I₀).card := by
    rcases inter_ge_of_nonadj_ld8 hC6 hS h13 hn13 (huI v₁ hv1) (huI v₃ hv3) with h | h <;> omega
  have hz_ex : 2 ≤ (G.neighborFinset v₂ ∩ G.neighborFinset v₄ ∩ I₀).card := by
    rcases inter_ge_of_nonadj_ld8 hC6 hS h24 hn24 (huI v₂ hv2) (huI v₄ hv4) with h | h <;> omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hx_ex
  obtain ⟨z, hz, hzx⟩ := Finset.exists_mem_ne hz_ex x
  have hx' := Finset.mem_inter.mp hx; have hx13 := Finset.mem_inter.mp hx'.1
  have hz' := Finset.mem_inter.mp hz; have hz24 := Finset.mem_inter.mp hz'.1
  have hUI : ∀ u ∈ U, ∀ w ∈ I₀, u ≠ w := fun u hu w hw heq => Finset.disjoint_left.mp hdisj hu (heq ▸ hw)
  exact false_of_six_cycle_ld8 hC6 v₁ x v₃ v₄ z v₂
    (hUI v₁ hv1 x hx'.2) h13 h14 (hUI v₁ hv1 z hz'.2) h12
    (hUI v₃ hv3 x hx'.2).symm (hUI v₄ hv4 x hx'.2).symm hzx.symm (hUI v₂ hv2 x hx'.2).symm
    h34 (hUI v₃ hv3 z hz'.2) h23.symm (hUI v₄ hv4 z hz'.2) h24.symm (hUI v₂ hv2 z hz'.2).symm
    ((mem_neighborFinset G v₁ x).mp hx13.1) ((mem_neighborFinset G v₃ x).mp hx13.2).symm
    e34 ((mem_neighborFinset G v₄ z).mp hz24.2) ((mem_neighborFinset G v₂ z).mp hz24.1).symm e12.symm

theorem u4_2k2_contra {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hC6 : IsC6Free G) {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U I₀ : Finset V} (hdisj : Disjoint U I₀)
    {v₁ v₂ v₃ v₄ : V} (hv1 : v₁ ∈ U) (hv2 : v₂ ∈ U) (hv3 : v₃ ∈ U) (hv4 : v₄ ∈ U)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (e12 : G.Adj v₁ v₂) (e34 : G.Adj v₃ v₄) (hn14 : ¬G.Adj v₁ v₄) (hn23 : ¬G.Adj v₂ v₃)
    {ex : V → ℕ} (hex_le1 : ex v₁ + ex v₂ + ex v₃ + ex v₄ ≤ 1)
    (hH_lb : ∀ u ∈ U, 4 - ex u ≤ ((edgeInducedGraph G S hS.1).neighborFinset u ∩ I₀).card) : False := by
  have huI : ∀ u ∈ U, u ∉ I₀ := fun u hu h => Finset.disjoint_left.mp hdisj hu h
  have hx_ex : 2 ≤ (G.neighborFinset v₁ ∩ G.neighborFinset v₄ ∩ I₀).card := by
    have h1 := hH_lb v₁ hv1; have h4 := hH_lb v₄ hv4
    rcases inter_ge_of_nonadj_ld8 hC6 hS h14 hn14 (huI v₁ hv1) (huI v₄ hv4) with h | h <;> omega
  have hy_ex : 2 ≤ (G.neighborFinset v₂ ∩ G.neighborFinset v₃ ∩ I₀).card := by
    have h2 := hH_lb v₂ hv2; have h3 := hH_lb v₃ hv3
    rcases inter_ge_of_nonadj_ld8 hC6 hS h23 hn23 (huI v₂ hv2) (huI v₃ hv3) with h | h <;> omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v₁ ∩ G.neighborFinset v₄ ∩ I₀).card)
  obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne hy_ex x
  have hx' := Finset.mem_inter.mp hx; have hx14 := Finset.mem_inter.mp hx'.1
  have hy' := Finset.mem_inter.mp hy; have hy23 := Finset.mem_inter.mp hy'.1
  have hUI : ∀ u ∈ U, ∀ w ∈ I₀, u ≠ w := fun u hu w hw heq => Finset.disjoint_left.mp hdisj hu (heq ▸ hw)
  exact false_of_six_cycle_ld8 hC6 v₁ v₂ y v₃ v₄ x
    h12 (hUI v₁ hv1 y hy'.2) h13 h14 (hUI v₁ hv1 x hx'.2)
    (hUI v₂ hv2 y hy'.2) h23 h24 (hUI v₂ hv2 x hx'.2)
    (hUI v₃ hv3 y hy'.2).symm (hUI v₄ hv4 y hy'.2).symm hyx
    h34 (hUI v₃ hv3 x hx'.2) (hUI v₄ hv4 x hx'.2)
    e12 ((mem_neighborFinset G v₂ y).mp hy23.1) ((mem_neighborFinset G v₃ y).mp hy23.2).symm
    e34 ((mem_neighborFinset G v₄ x).mp hx14.2) ((mem_neighborFinset G v₁ x).mp hx14.1).symm

theorem u4_4k1_contra {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hC6 : IsC6Free G) {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U C₀ I₀ : Finset V} (hU_C : Disjoint U C₀) (hU_I : Disjoint U I₀) (hC_I : Disjoint C₀ I₀)
    {u₁ u₂ u₃ u₄ : V} (hu1 : u₁ ∈ U) (hu2 : u₂ ∈ U) (hu3 : u₃ ∈ U) (hu4 : u₄ ∈ U)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h14 : u₁ ≠ u₄) (h23 : u₂ ≠ u₃) (h24 : u₂ ≠ u₄) (h34 : u₃ ≠ u₄)
    (hU_eq : U = {u₁, u₂, u₃, u₄}) (hn_all : ∀ a ∈ U, ∀ b ∈ U, ¬G.Adj a b)
    (hC_p3 : (G.neighborFinset u₁ ∩ C₀).card = 3 ∨ (G.neighborFinset u₂ ∩ C₀).card = 3 ∨
      (G.neighborFinset u₃ ∩ C₀).card = 3 ∨ (G.neighborFinset u₄ ∩ C₀).card = 3 →
      ∃ p q r, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ C₀ = {p, q, r} ∧
        (edgeInducedGraph G S hS.1).Adj p q ∧ (edgeInducedGraph G S hS.1).Adj q r)
    (hcx_le : ∀ x ∈ U, (G.neighborFinset x ∩ C₀).card ≤ 3)
    {ex : V → ℕ} (hex_sum : ex u₁ + ex u₂ + ex u₃ + ex u₄ ≤ 3)
    (hrx_le : ∀ x ∈ U, ((G.neighborFinset x \ (edgeInducedGraph G S hS.1).neighborFinset x) ∩ I₀).card ≤ ex x)
    (hH_lb : ∀ x ∈ U, 8 - (G.neighborFinset x ∩ C₀).card - ex x ≤
      ((edgeInducedGraph G S hS.1).neighborFinset x ∩ I₀).card) : False := by
  have huI : ∀ u ∈ U, u ∉ I₀ := fun u hu h => Finset.disjoint_left.mp hU_I hu h
  have hex_ub : ∀ x ∈ U, ex x ≤ 3 := fun x hx => by
    simp only [hU_eq, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  by_cases hex3 : (G.neighborFinset u₁ ∩ C₀).card = 3 ∨ (G.neighborFinset u₂ ∩ C₀).card = 3 ∨
      (G.neighborFinset u₃ ∩ C₀).card = 3 ∨ (G.neighborFinset u₄ ∩ C₀).card = 3
  · obtain ⟨p, q, r, hpq, hpr, hqr, hC_eq, hpq_H, hqr_H⟩ := hC_p3 hex3
    have hqC : q ∈ C₀ := by rw [hC_eq]; simp
    have hH2 : ∀ x ∈ U, 2 ≤ ((edgeInducedGraph G S hS.1).neighborFinset x ∩ I₀).card := fun x hx => by
      have := hH_lb x hx; have := hcx_le x hx; have := hex_ub x hx; omega
    have hcx_nbr : ∀ u ∈ U, (G.neighborFinset u ∩ C₀).card = 3 →
        ∀ v ∈ U, u ≠ v → (G.neighborFinset v ∩ C₀).card = 1 ∧ G.Adj v q := fun u hu h3 v hv huv =>
      u4_c0_p3_cx3_nbr hC6 hS hU_C hU_I hC_I hpq hpr hqr hC_eq hpq_H hqr_H hu hv huv
        (hn_all u hu v hv) h3 (hH2 u hu) (hH2 v hv)
    have hshare : ∀ {a b c d : V}, a ∈ U → b ∈ U → c ∈ U → d ∈ U →
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        (G.neighborFinset a ∩ C₀).card = 3 → False := fun {a b c d} ha hb hc hd hab hac had hbc hbd hcd ha3 => by
      have hb1 := hcx_nbr a ha ha3 b hb hab; have hc1 := hcx_nbr a ha ha3 c hc hac; have hd1 := hcx_nbr a ha ha3 d hd had
      have hHb_lb := hH_lb b hb; have hHc_lb := hH_lb c hc; have hHd_lb := hH_lb d hd
      have hxb := hex_ub b hb; have hxc := hex_ub c hc; have hxd := hex_ub d hd
      have hHb4 : 4 ≤ ((edgeInducedGraph G S hS.1).neighborFinset b ∩ I₀).card := by omega
      have hHc4 : 4 ≤ ((edgeInducedGraph G S hS.1).neighborFinset c ∩ I₀).card := by omega
      have hHd4 : 4 ≤ ((edgeInducedGraph G S hS.1).neighborFinset d ∩ I₀).card := by omega
      have hbd1 : 1 ≤ (G.neighborFinset b ∩ G.neighborFinset d ∩ I₀).card := by
        rcases inter_ge_of_nonadj_ld8 hC6 hS hbd (hn_all b hb d hd) (huI b hb) (huI d hd) with h | h <;> omega
      have hcd2 : 2 ≤ (G.neighborFinset c ∩ G.neighborFinset d ∩ I₀).card := by
        rcases inter_ge_of_nonadj_ld8 hC6 hS hcd (hn_all c hc d hd) (huI c hc) (huI d hd) with h | h <;> omega
      exact u4_c0_shared_pair_c6 hC6 hU_C hU_I hC_I hb hc hd hbc hbd hcd hqC hb1.2 hc1.2 hbd1 hcd2
    rcases hex3 with h1 | h2 | h3 | h4
    · exact hshare hu1 hu2 hu3 hu4 h12 h13 h14 h23 h24 h34 h1
    · exact hshare hu2 hu1 hu3 hu4 h12.symm h23 h24 h13 h14 h34 h2
    · exact hshare hu3 hu1 hu2 hu4 h13.symm h23.symm h34 h12 h14 h24 h3
    · exact hshare hu4 hu1 hu2 hu3 h14.symm h24.symm h34.symm h12 h13 h23 h4
  · push Not at hex3
    have hcx2 : ∀ x ∈ U, (G.neighborFinset x ∩ C₀).card ≤ 2 := fun x hx => by
      have hle3 := hcx_le x hx
      simp only [hU_eq, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> omega
    have h3ge5 : ∀ {a b c d : V}, a ∈ U → b ∈ U → c ∈ U → d ∈ U →
        a ≠ b → a ≠ c → b ≠ c →
        ((edgeInducedGraph G S hS.1).neighborFinset d ∩ I₀).card ≤ 4 → ex d + (ex a + ex b + ex c) ≤ 3 → False :=
      fun {a b c d} ha hb hc hd hab hac hbc hle4 hsum_ad => by
      have hxd : 2 ≤ ex d := by have := hH_lb d hd; have := hcx2 d hd; omega
      have hxa : 5 ≤ ((edgeInducedGraph G S hS.1).neighborFinset a ∩ I₀).card := by
        have := hH_lb a ha; have := hcx2 a ha; omega
      have hxb : 5 ≤ ((edgeInducedGraph G S hS.1).neighborFinset b ∩ I₀).card := by
        have := hH_lb b hb; have := hcx2 b hb; omega
      have hxc : 5 ≤ ((edgeInducedGraph G S hS.1).neighborFinset c ∩ I₀).card := by
        have := hH_lb c hc; have := hcx2 c hc; omega
      have rxa := hrx_le a ha; have rxb := hrx_le b hb; have rxc := hrx_le c hc
      exact u4_three_indep_sum hC6 hS hU_I ha hb hc hab hac hbc (hn_all a ha b hb) (hn_all b hb c hc)
        (hn_all a ha c hc) hxa hxb hxc (by omega)
    by_cases h4_1 : ((edgeInducedGraph G S hS.1).neighborFinset u₁ ∩ I₀).card ≤ 4
    · exact h3ge5 hu2 hu3 hu4 hu1 h23 h24 h34 h4_1 (by omega)
    · by_cases h4_2 : ((edgeInducedGraph G S hS.1).neighborFinset u₂ ∩ I₀).card ≤ 4
      · exact h3ge5 hu1 hu3 hu4 hu2 h13 h14 h34 h4_2 (by omega)
      · by_cases h4_3 : ((edgeInducedGraph G S hS.1).neighborFinset u₃ ∩ I₀).card ≤ 4
        · exact h3ge5 hu1 hu2 hu4 hu3 h12 h14 h24 h4_3 (by omega)
        · by_cases h4_4 : ((edgeInducedGraph G S hS.1).neighborFinset u₄ ∩ I₀).card ≤ 4
          · exact h3ge5 hu1 hu2 hu3 hu4 h12 h13 h23 h4_4 (by omega)
          · let ind : V → V → ℕ := fun a b =>
              if (((edgeInducedGraph G S hS.1).neighborFinset a ∩ I₀) \ (G.neighborFinset b ∩ I₀)).card ≤ 1 then 1 else 0
            have hpair : ∀ a b, a ≠ b → a ∈ U → b ∈ U → 1 ≤ ind a b + ind b a := fun a b hab ha hb => by
              rcases u4_pair_miss_le_one hC6 hS hab (hn_all a ha b hb) (huI a ha) (huI b hb) with h | h <;>
                simp [ind, h]
            have hout : ∀ {a b c d : V}, a ∈ U → b ∈ U → c ∈ U → d ∈ U →
                a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
                5 ≤ ((edgeInducedGraph G S hS.1).neighborFinset a ∩ I₀).card → ind a b + ind a c + ind a d ≤ 1 :=
              fun {a b c d} ha hb hc hd hab hac had hbc hbd hcd h5 => by
              by_contra hgt
              have hc2 : ∀ {y z : V}, y ∈ U → z ∈ U → a ≠ y → a ≠ z → y ≠ z →
                  ind a y = 1 → ind a z = 1 → False := fun {y z} hy hz hay haz hyz iy iz => by
                have c1 : (((edgeInducedGraph G S hS.1).neighborFinset a ∩ I₀) \ (G.neighborFinset y ∩ I₀)).card ≤ 1 := by
                  by_contra h; simp [ind, h] at iy
                have c2 : (((edgeInducedGraph G S hS.1).neighborFinset a ∩ I₀) \ (G.neighborFinset z ∩ I₀)).card ≤ 1 := by
                  by_contra h; simp [ind, h] at iz
                exact u4_two_out_arrow_contra hC6 hS hU_I ha hy hz hay haz hyz h5 c1 c2
              have h01 : ∀ x, ind a x = 0 ∨ ind a x = 1 := fun x => by dsimp only [ind]; split_ifs <;> simp
              rcases h01 b with ib | ib <;> rcases h01 c with ic | ic <;> rcases h01 d with id | id
              all_goals first
                | omega
                | exact hc2 hb hc hab hac hbc ib ic
                | exact hc2 hb hd hab had hbd ib id
                | exact hc2 hc hd hac had hcd ic id
            have o1 := hout hu1 hu2 hu3 hu4 h12 h13 h14 h23 h24 h34 (by omega)
            have o2 := hout hu2 hu1 hu3 hu4 h12.symm h23 h24 h13 h14 h34 (by omega)
            have o3 := hout hu3 hu1 hu2 hu4 h13.symm h23.symm h34 h12 h14 h24 (by omega)
            have o4 := hout hu4 hu1 hu2 hu3 h14.symm h24.symm h34.symm h12 h13 h23 (by omega)
            have p12 := hpair u₁ u₂ h12 hu1 hu2; have p13 := hpair u₁ u₃ h13 hu1 hu3
            have p14 := hpair u₁ u₄ h14 hu1 hu4; have p23 := hpair u₂ u₃ h23 hu2 hu3
            have p24 := hpair u₂ u₄ h24 hu2 hu4; have p34 := hpair u₃ u₄ h34 hu3 hu4
            omega

theorem sum_deg_inter_eq_twice_card_induce_ld8 {V : Type*} [Fintype V]
    (G : SimpleGraph V) (A : Finset V) :
    ∑ u ∈ A, (G.neighborFinset u ∩ A).card = 2 * (G.induce (A : Set V)).edgeFinset.card := by
  have hdeg : ∀ u : A, (G.induce (A : Set V)).degree u = (G.neighborFinset u.1 ∩ A).card := fun u => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ => w.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro w hw
      have hadj : G.Adj u.1 w.1 := (mem_neighborFinset (G.induce (A : Set V)) u w).mp hw
      exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G u.1 w.1).mpr hadj, w.2⟩
    · intro w hw; have hw' := Finset.mem_inter.mp hw
      exact ⟨⟨w, hw'.2⟩, (mem_neighborFinset (G.induce (A : Set V)) u ⟨w, hw'.2⟩).mpr
        ((mem_neighborFinset G u.1 w).mp hw'.1), rfl⟩
  have hsum : ∑ u : A, (G.induce (A : Set V)).degree u = 2 * (G.induce (A : Set V)).edgeFinset.card :=
    SimpleGraph.sum_degrees_eq_twice_card_edges (G.induce (A : Set V))
  have h1 : ∑ u ∈ A, (G.neighborFinset u ∩ A).card = ∑ u : A, (G.induce (A : Set V)).degree u := by
    rw [← Finset.sum_coe_sort A]; exact Finset.sum_congr rfl fun u _ => (hdeg u).symm
  omega

theorem card_nbr_quad_ld8 {V : Type*} [Fintype V] (G : SimpleGraph V) {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (G.neighborFinset a ∩ {a, b, c, d}).card =
      (if G.Adj a b then 1 else 0) + (if G.Adj a c then 1 else 0) + (if G.Adj a d then 1 else 0) := by
  have heq : G.neighborFinset a ∩ {a, b, c, d} =
      (if G.Adj a b then {b} else ∅) ∪
        ((if G.Adj a c then {c} else ∅) ∪ (if G.Adj a d then {d} else ∅)) := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hadj, rfl | rfl | rfl | rfl⟩
      · exact absurd hadj (SimpleGraph.irrefl _)
      · left; simp [hadj]
      · right; left; simp [hadj]
      · right; right; simp [hadj]
    · rintro (h | h | h) <;> split_ifs at h with h1 <;> simp at h <;> subst h <;> simp [h1]
  by_cases h1 : G.Adj a b <;> by_cases h2 : G.Adj a c <;> by_cases h3 : G.Adj a d <;>
    simp [heq, h1, h2, h3, hbc, hbd, hcd, hbc.symm, Finset.card_insert_of_notMem]

theorem sum_quad_eq_ld8 {V : Type*} (f : V → ℕ) {U : Finset V} {a b c d : V}
    (hU : U = {a, b, c, d})
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∑ x ∈ U, f x = f a + f b + f c + f d := by
  rw [hU, Finset.sum_insert (by simp [hab, hac, had]),
    Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_insert (by simp [hcd]),
    Finset.sum_singleton]
  omega

theorem quad_edge_formula_ld8 {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U : Finset V} {a b c d : V} (hU : U = {a, b, c, d})
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (G.induce (U : Set V)).edgeFinset.card =
      (if G.Adj a b then 1 else 0) + (if G.Adj a c then 1 else 0) + (if G.Adj a d then 1 else 0) +
      (if G.Adj b c then 1 else 0) + (if G.Adj b d then 1 else 0) + (if G.Adj c d then 1 else 0) := by
  have h2 := sum_deg_inter_eq_twice_card_induce_ld8 G U
  rw [sum_quad_eq_ld8 (fun u => (G.neighborFinset u ∩ U).card) hU hab hac had hbc hbd hcd] at h2
  have hUa : U = {a, b, c, d} := hU
  have hUb : U = {b, a, c, d} := by
    rw [hU]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩
  have hUc : U = {c, a, b, d} := by
    rw [hU]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩
  have hUd : U = {d, a, b, c} := by
    rw [hU]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩
  have ha := card_nbr_quad_ld8 G hab hac had hbc hbd hcd
  have hb := card_nbr_quad_ld8 G hab.symm hbc hbd hac had hcd
  have hc := card_nbr_quad_ld8 G hac.symm hbc.symm hcd hab had hbd
  have hd := card_nbr_quad_ld8 G had.symm hbd.symm hcd.symm hab hac hbc
  have h_comm : ∀ x y, G.Adj x y = G.Adj y x := fun x y => propext ⟨fun h => h.symm, fun h => h.symm⟩
  rw [← hUa] at ha; rw [← hUb] at hb; rw [← hUc] at hc; rw [← hUd] at hd
  simp only [h_comm b a, h_comm c a, h_comm d a, h_comm c b, h_comm d b, h_comm d c] at hb hc hd
  omega

theorem exists_p3_of_card_le_three_edges_ge_two_ld8 {V : Type*} [Fintype V]
    (H : SimpleGraph V) {C₀ : Finset V} (hC3 : C₀.card ≤ 3)
    (hE2 : 2 ≤ (H.induce (C₀ : Set V)).edgeFinset.card) :
    ∃ p q r, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ C₀ = {p, q, r} ∧ H.Adj p q ∧ H.Adj q r := by
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (H.induce (C₀ : Set V)).edgeFinset.card)
  induction e₁ using Sym2.ind with | _ a₁ b₁ =>
  induction e₂ using Sym2.ind with | _ a₂ b₂ =>
  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he₁ he₂
  have hne1 : a₁.1 ≠ b₁.1 := H.ne_of_adj he₁
  have hne2 : a₂.1 ≠ b₂.1 := H.ne_of_adj he₂
  have hne_val : s(a₁.1, b₁.1) ≠ s(a₂.1, b₂.1) := by
    intro h; apply hne
    rw [Sym2.eq_iff] at h ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
    · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
  have join : ∀ p q y z : V, p ∈ C₀ → q ∈ C₀ → y ∈ C₀ → z ∈ C₀ →
      p ≠ q → y ≠ z → H.Adj p q → H.Adj y z → q = y → s(p, q) ≠ s(y, z) →
      ∃ p' q' r', p' ≠ q' ∧ p' ≠ r' ∧ q' ≠ r' ∧ C₀ = {p', q', r'} ∧ H.Adj p' q' ∧ H.Adj q' r' :=
    fun p q y z hp hq hy hz hpq hyz hpq_adj hyz_adj hqy hne_s => by
    subst hqy
    have hpz : p ≠ z := by
      intro he; subst he; exact hne_s (by rw [Sym2.eq_swap])
    have hsub : ({p, q, z} : Finset V) ⊆ C₀ := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have hcard3 : ({p, q, z} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hpq, hpz]), Finset.card_pair hyz]
    have hC_eq : C₀ = {p, q, z} :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [hcard3]; exact hC3)).symm
    exact ⟨p, q, z, hpq, hpz, hyz, hC_eq, hpq_adj, hyz_adj⟩
  by_cases hba : b₁.1 = a₂.1
  · exact join a₁.1 b₁.1 a₂.1 b₂.1 a₁.2 b₁.2 a₂.2 b₂.2 hne1 hne2 he₁ he₂ hba hne_val
  · by_cases hbb : b₁.1 = b₂.1
    · exact join a₁.1 b₁.1 b₂.1 a₂.1 a₁.2 b₁.2 b₂.2 a₂.2 hne1 hne2.symm he₁ he₂.symm hbb
        (by simpa only [Sym2.eq_swap] using hne_val)
    · by_cases haa : a₁.1 = a₂.1
      · exact join b₁.1 a₁.1 a₂.1 b₂.1 b₁.2 a₁.2 a₂.2 b₂.2 hne1.symm hne2 he₁.symm he₂ haa
          (by simpa only [Sym2.eq_swap] using hne_val)
      · by_cases hab : a₁.1 = b₂.1
        · exact join b₁.1 a₁.1 b₂.1 a₂.1 b₁.2 a₁.2 b₂.2 a₂.2 hne1.symm hne2.symm he₁.symm he₂.symm hab
            (by simpa only [Sym2.eq_swap] using hne_val)
        · have hsub4 : ({a₁.1, b₁.1, a₂.1, b₂.1} : Finset V) ⊆ C₀ := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl | rfl
            · exact a₁.2
            · exact b₁.2
            · exact a₂.2
            · exact b₂.2
          have hc4 : ({a₁.1, b₁.1, a₂.1, b₂.1} : Finset V).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hne1, haa, hab]),
              Finset.card_insert_of_notMem (by simp [hba, hbb]), Finset.card_pair hne2]
          have := Finset.card_le_card hsub4
          omega

end LD8
