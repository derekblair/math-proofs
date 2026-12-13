/-
  `LD8/CaseU4_Tools_D8.lean`: Structural `I₀`/`C₀`/`C₆` helper lemmas for Barrier 4 (`|U| = 4`, `8 ≤ Δ`).
  Does NOT import `LD10.CaseU4_K3` (`CRITIQUE_1C.md` `MAJOR-1`).
-/

import LD8.CommonP3u
import LD10.CaseU5_SumBound
import LD3.CaseU4

namespace LD8

open scoped Classical
open SimpleGraph CCKP43 LD3 LD10

theorem k33_free_common_le_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hC6 : IsC6Free G) {U I₀ : Finset V} (hdisj : Disjoint U I₀)
    {u₁ u₂ u₃ : V} (hu1 : u₁ ∈ U) (hu2 : u₂ ∈ U) (hu3 : u₃ ∈ U)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃) :
    (G.neighborFinset u₁ ∩ G.neighborFinset u₂ ∩ G.neighborFinset u₃ ∩ I₀).card ≤ 2 := by
  by_contra hgt
  obtain ⟨T, hT_sub, hT3⟩ := Finset.exists_subset_card_eq (by omega :
    3 ≤ (G.neighborFinset u₁ ∩ G.neighborFinset u₂ ∩ G.neighborFinset u₃ ∩ I₀).card)
  obtain ⟨x₁, x₂, x₃, hx12, hx13, hx23, hT⟩ := Finset.card_eq_three.mp hT3
  have hx1 := hT_sub (by rw [hT]; simp : x₁ ∈ T)
  have hx2 := hT_sub (by rw [hT]; simp : x₂ ∈ T)
  have hx3 := hT_sub (by rw [hT]; simp : x₃ ∈ T)
  have hUI : ∀ u ∈ U, ∀ x ∈ G.neighborFinset u₁ ∩ G.neighborFinset u₂ ∩ G.neighborFinset u₃ ∩ I₀,
      u ≠ x := fun u hu x hx heq =>
    Finset.disjoint_left.mp hdisj hu (heq ▸ (Finset.mem_inter.mp hx).2)
  have hadj : ∀ {u x}, x ∈ G.neighborFinset u₁ ∩ G.neighborFinset u₂ ∩ G.neighborFinset u₃ ∩ I₀ →
      (u = u₁ ∨ u = u₂ ∨ u = u₃) → G.Adj u x := fun hx hu => by
    have h1 := Finset.mem_inter.mp (Finset.mem_inter.mp hx).1
    have h2 := Finset.mem_inter.mp h1.1
    rcases hu with rfl | rfl | rfl
    · exact (mem_neighborFinset G _ _).mp h2.1
    · exact (mem_neighborFinset G _ _).mp h2.2
    · exact (mem_neighborFinset G _ _).mp h1.2
  exact false_of_six_cycle_ld8 hC6 u₁ x₁ u₂ x₂ u₃ x₃
    (hUI u₁ hu1 x₁ hx1) h12 (hUI u₁ hu1 x₂ hx2) h13 (hUI u₁ hu1 x₃ hx3)
    (hUI u₂ hu2 x₁ hx1).symm hx12 (hUI u₃ hu3 x₁ hx1).symm hx13
    (hUI u₂ hu2 x₂ hx2) h23 (hUI u₂ hu2 x₃ hx3) (hUI u₃ hu3 x₂ hx2).symm hx23 (hUI u₃ hu3 x₃ hx3)
    (hadj hx1 (Or.inl rfl)) (hadj hx1 (Or.inr (Or.inl rfl))).symm
    (hadj hx2 (Or.inr (Or.inl rfl))) (hadj hx2 (Or.inr (Or.inr rfl))).symm
    (hadj hx3 (Or.inr (Or.inr rfl))) (hadj hx3 (Or.inl rfl)).symm

theorem u4_pair_miss_le_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hC6 : IsC6Free G) {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {I₀ : Finset V} {u₁ u₂ : V} (hu12 : u₁ ≠ u₂) (hn12 : ¬G.Adj u₁ u₂)
    (hu1I : u₁ ∉ I₀) (hu2I : u₂ ∉ I₀) :
    let H := edgeInducedGraph G S hS.1
    ((H.neighborFinset u₁ ∩ I₀) \ (G.neighborFinset u₂ ∩ I₀)).card ≤ 1 ∨
    ((H.neighborFinset u₂ ∩ I₀) \ (G.neighborFinset u₁ ∩ I₀)).card ≤ 1 := by
  intro H
  by_contra hboth; push Not at hboth
  obtain ⟨x₁, hx1, x₂, hx2, hx12⟩ := Finset.one_lt_card.mp (by omega :
    1 < ((H.neighborFinset u₁ ∩ I₀) \ (G.neighborFinset u₂ ∩ I₀)).card)
  obtain ⟨y₁, hy1, y₂, hy2, hy12⟩ := Finset.one_lt_card.mp (by omega :
    1 < ((H.neighborFinset u₂ ∩ I₀) \ (G.neighborFinset u₁ ∩ I₀)).card)
  have hxy : ∀ {x y : V},
      x ∈ (H.neighborFinset u₁ ∩ I₀) \ (G.neighborFinset u₂ ∩ I₀) →
      y ∈ (H.neighborFinset u₂ ∩ I₀) \ (G.neighborFinset u₁ ∩ I₀) →
      x ≠ y ∧ u₁ ≠ x ∧ u₁ ≠ y ∧ u₂ ≠ x ∧ u₂ ≠ y ∧ G.Adj x y := fun {x y} hx hy => by
    have hx' := Finset.mem_sdiff.mp hx; have hy' := Finset.mem_sdiff.mp hy
    have hxI := Finset.mem_inter.mp hx'.1; have hyI := Finset.mem_inter.mp hy'.1
    have hux : H.Adj u₁ x := (mem_neighborFinset H u₁ x).mp hxI.1
    have huy : H.Adj u₂ y := (mem_neighborFinset H u₂ y).mp hyI.1
    have hxG : G.Adj u₁ x := edgeInducedGraph_le G S hS.1 hux
    have hnx2 : ¬G.Adj u₂ x := fun h => hx'.2 (Finset.mem_inter.mpr ⟨(mem_neighborFinset G u₂ x).mpr h, hxI.2⟩)
    have hny1 : ¬G.Adj u₁ y := fun h => hy'.2 (Finset.mem_inter.mpr ⟨(mem_neighborFinset G u₁ y).mpr h, hyI.2⟩)
    have hxy_ne : x ≠ y := fun h => hny1 (h ▸ hxG)
    have hu1x : u₁ ≠ x := fun h => hu1I (h ▸ hxI.2)
    have hu1y : u₁ ≠ y := fun h => hu1I (h ▸ hyI.2)
    have hu2x : u₂ ≠ x := fun h => hu2I (h ▸ hxI.2)
    have hu2y : u₂ ≠ y := fun h => hu2I (h ▸ hyI.2)
    have hx_S : s(u₁, x) ∈ S := (edgeInducedGraph_edgeFinset G S hS.1) ▸ H.mem_edgeFinset.mpr (H.mem_edgeSet.mpr hux)
    have hy_S : s(u₂, y) ∈ S := (edgeInducedGraph_edgeFinset G S hS.1) ▸ H.mem_edgeFinset.mpr (H.mem_edgeSet.mpr huy)
    obtain ⟨q₁, q₂, hq1, hq2, hq⟩ := hS.2 s(u₁, x) hx_S s(u₂, y) hy_S
    have hq1' : q₁ = u₁ ∨ q₁ = x := by simpa only [Sym2.mem_iff] using hq1
    have hq2' : q₂ = u₂ ∨ q₂ = y := by simpa only [Sym2.mem_iff] using hq2
    have hadj_xy : G.Adj x y := by
      rcases hq with heq | hadj
      · rcases hq1' with h1 | h1 <;> rcases hq2' with h2 | h2
        · exact absurd (h1.symm.trans (heq.trans h2)) hu12
        · exact absurd (h1.symm.trans (heq.trans h2)) hu1y
        · exact absurd (h1.symm.trans (heq.trans h2)) hu2x.symm
        · exact absurd (h1.symm.trans (heq.trans h2)) hxy_ne
      · rcases hq1' with h1 | h1 <;> rcases hq2' with h2 | h2
        · exact absurd (h1 ▸ h2 ▸ hadj) hn12
        · exact absurd (h1 ▸ h2 ▸ hadj) hny1
        · exact absurd (h1 ▸ h2 ▸ hadj).symm hnx2
        · exact h1 ▸ h2 ▸ hadj
    exact ⟨hxy_ne, hu1x, hu1y, hu2x, hu2y, hadj_xy⟩
  have h11 := hxy hx1 hy1; have h12 := hxy hx1 hy2; have h21 := hxy hx2 hy1; have h22 := hxy hx2 hy2
  have hux1 : G.Adj u₁ x₁ := edgeInducedGraph_le G S hS.1 ((mem_neighborFinset H u₁ x₁).mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx1).1).1)
  have hux2 : G.Adj u₁ x₂ := edgeInducedGraph_le G S hS.1 ((mem_neighborFinset H u₁ x₂).mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx2).1).1)
  have huy1 : G.Adj u₂ y₁ := edgeInducedGraph_le G S hS.1 ((mem_neighborFinset H u₂ y₁).mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hy1).1).1)
  have huy2 : G.Adj u₂ y₂ := edgeInducedGraph_le G S hS.1 ((mem_neighborFinset H u₂ y₂).mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hy2).1).1)
  exact false_of_six_cycle_ld8 hC6 u₁ x₁ y₁ u₂ y₂ x₂
    h11.2.1 h11.2.2.1 hu12 h12.2.2.1 h22.2.1 h11.1 h11.2.2.2.1.symm h12.1 hx12
    h11.2.2.2.2.1.symm hy12 h21.1.symm h22.2.2.2.2.1 h22.2.2.2.1 h22.1.symm
    hux1 h11.2.2.2.2.2 huy1.symm huy2 h22.2.2.2.2.2.symm hux2.symm

theorem u4_inter_of_miss_le_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hC6 : IsC6Free G) {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {I₀ : Finset V} {u₁ u₂ : V} (hu12 : u₁ ≠ u₂) (hn12 : ¬G.Adj u₁ u₂)
    (hu1I : u₁ ∉ I₀) (hu2I : u₂ ∉ I₀) :
    let H := edgeInducedGraph G S hS.1
    let G₁ := G.neighborFinset u₁ ∩ I₀; let G₂ := G.neighborFinset u₂ ∩ I₀
    (H.neighborFinset u₁ ∩ I₀).card - 1 ≤ (G₁ ∩ G₂).card ∨
    (H.neighborFinset u₂ ∩ I₀).card - 1 ≤ (G₁ ∩ G₂).card := by
  intro H G₁ G₂
  have hsub_H : ∀ u, H.neighborFinset u ∩ I₀ ⊆ G.neighborFinset u ∩ I₀ := fun u z hz =>
    Finset.mem_inter.mpr ⟨(mem_neighborFinset G u z).mpr (edgeInducedGraph_le G S hS.1
      ((mem_neighborFinset H u z).mp (Finset.mem_inter.mp hz).1)), (Finset.mem_inter.mp hz).2⟩
  rcases u4_pair_miss_le_one hC6 hS hu12 hn12 hu1I hu2I with h1 | h2
  · left
    have hs := Finset.card_sdiff_add_card_inter (H.neighborFinset u₁ ∩ I₀) G₂
    have hle : ((H.neighborFinset u₁ ∩ I₀) ∩ G₂).card ≤ (G₁ ∩ G₂).card := Finset.card_le_card fun z hz =>
      Finset.mem_inter.mpr ⟨hsub_H u₁ (Finset.mem_inter.mp hz).1, (Finset.mem_inter.mp hz).2⟩
    dsimp only [H, G₁, G₂] at hs hle ⊢; omega
  · right
    have hs := Finset.card_sdiff_add_card_inter (H.neighborFinset u₂ ∩ I₀) G₁
    have hle : ((H.neighborFinset u₂ ∩ I₀) ∩ G₁).card ≤ (G₁ ∩ G₂).card := Finset.card_le_card fun z hz =>
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).2, hsub_H u₂ (Finset.mem_inter.mp hz).1⟩
    dsimp only [H, G₁, G₂] at hs hle ⊢; omega

theorem u4_miss_arrow_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hC6 : IsC6Free G) {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U I₀ : Finset V} (hdisj : Disjoint U I₀) {u₁ u₂ u₃ : V}
    (hu1 : u₁ ∈ U) (hu2 : u₂ ∈ U) (hu3 : u₃ ∈ U) (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (h1 : (((edgeInducedGraph G S hS.1).neighborFinset u₁ ∩ I₀) \ (G.neighborFinset u₂ ∩ I₀)).card ≤ 1)
    (h3 : (((edgeInducedGraph G S hS.1).neighborFinset u₃ ∩ I₀) \ (G.neighborFinset u₁ ∩ I₀)).card ≤ 1) :
    let H := edgeInducedGraph G S hS.1
    (H.neighborFinset u₃ ∩ I₀).card ≤ ((G.neighborFinset u₁ \ H.neighborFinset u₁) ∩ I₀).card + 4 := by
  intro H
  let G₁ := G.neighborFinset u₁ ∩ I₀; let G₂ := G.neighborFinset u₂ ∩ I₀; let G₃ := G.neighborFinset u₃ ∩ I₀
  let H₁ := H.neighborFinset u₁ ∩ I₀; let H₃ := H.neighborFinset u₃ ∩ I₀
  have hH1_sub : H₁ ⊆ G₁ := fun z hz => Finset.mem_inter.mpr
    ⟨(mem_neighborFinset G u₁ z).mpr (edgeInducedGraph_le G S hS.1 ((mem_neighborFinset H u₁ z).mp (Finset.mem_inter.mp hz).1)),
      (Finset.mem_inter.mp hz).2⟩
  have hH3_sub : H₃ ⊆ G₃ := fun z hz => Finset.mem_inter.mpr
    ⟨(mem_neighborFinset G u₃ z).mpr (edgeInducedGraph_le G S hS.1 ((mem_neighborFinset H u₃ z).mp (Finset.mem_inter.mp hz).1)),
      (Finset.mem_inter.mp hz).2⟩
  have hG12 : H₁.card - 1 ≤ (G₁ ∩ G₂).card := by
    have hs := Finset.card_sdiff_add_card_inter H₁ G₂
    have hle : (H₁ ∩ G₂).card ≤ (G₁ ∩ G₂).card := Finset.card_le_card fun z hz =>
      Finset.mem_inter.mpr ⟨hH1_sub (Finset.mem_inter.mp hz).1, (Finset.mem_inter.mp hz).2⟩
    dsimp only [H₁, G₁, G₂, H] at hs hle h1 ⊢; omega
  have hG31 : H₃.card - 1 ≤ (G₁ ∩ G₃).card := by
    have hs := Finset.card_sdiff_add_card_inter H₃ G₁
    have hle : (H₃ ∩ G₁).card ≤ (G₁ ∩ G₃).card := Finset.card_le_card fun z hz =>
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).2, hH3_sub (Finset.mem_inter.mp hz).1⟩
    dsimp only [H₃, G₁, G₃, H] at hs hle h3 ⊢; omega
  have hinc := Finset.card_union_add_card_inter (G₁ ∩ G₂) (G₁ ∩ G₃)
  have hunion : ((G₁ ∩ G₂) ∪ (G₁ ∩ G₃)).card ≤ G₁.card :=
    Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  have hinter_eq : (G₁ ∩ G₂) ∩ (G₁ ∩ G₃) =
      G.neighborFinset u₁ ∩ G.neighborFinset u₂ ∩ G.neighborFinset u₃ ∩ I₀ := by
    ext z; simp only [G₁, G₂, G₃, Finset.mem_inter]; tauto
  have hinter2 := k33_free_common_le_two hC6 hdisj hu1 hu2 hu3 h12 h13 h23
  have hG1_eq : G₁.card = H₁.card + ((G.neighborFinset u₁ \ H.neighborFinset u₁) ∩ I₀).card := by
    have hsplit : G₁ \ H₁ = (G.neighborFinset u₁ \ H.neighborFinset u₁) ∩ I₀ := by
      ext z; simp only [G₁, H₁, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hs := Finset.card_sdiff_add_card_eq_card hH1_sub; rw [hsplit] at hs; omega
  rw [hinter_eq] at hinc
  dsimp only [H₁, H₃, G₁, G₂, G₃, H] at hG12 hG31 hinc hunion hG1_eq ⊢
  omega

theorem u4_two_out_arrow_contra {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hC6 : IsC6Free G) {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U I₀ : Finset V} (hdisj : Disjoint U I₀) {a b c : V}
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hge5 : 5 ≤ ((edgeInducedGraph G S hS.1).neighborFinset a ∩ I₀).card)
    (h1 : (((edgeInducedGraph G S hS.1).neighborFinset a ∩ I₀) \ (G.neighborFinset b ∩ I₀)).card ≤ 1)
    (h2 : (((edgeInducedGraph G S hS.1).neighborFinset a ∩ I₀) \ (G.neighborFinset c ∩ I₀)).card ≤ 1) :
    False := by
  let H := edgeInducedGraph G S hS.1
  let Hₐ := H.neighborFinset a ∩ I₀
  let Gₐ := G.neighborFinset a ∩ I₀; let G_b := G.neighborFinset b ∩ I₀; let G_c := G.neighborFinset c ∩ I₀
  have hHa_sub : Hₐ ⊆ Gₐ := fun z hz => Finset.mem_inter.mpr
    ⟨(mem_neighborFinset G a z).mpr (edgeInducedGraph_le G S hS.1 ((mem_neighborFinset H a z).mp (Finset.mem_inter.mp hz).1)),
      (Finset.mem_inter.mp hz).2⟩
  have s1 := Finset.card_sdiff_add_card_inter Hₐ G_b; have s2 := Finset.card_sdiff_add_card_inter Hₐ G_c
  have s3 := Finset.card_union_add_card_inter (Hₐ ∩ G_b) (Hₐ ∩ G_c)
  have hun : ((Hₐ ∩ G_b) ∪ (Hₐ ∩ G_c)).card ≤ Hₐ.card :=
    Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  have hi : ((Hₐ ∩ G_b) ∩ (Hₐ ∩ G_c)).card ≤ (G.neighborFinset a ∩ G.neighborFinset b ∩ G.neighborFinset c ∩ I₀).card := by
    refine Finset.card_le_card fun z hz => ?_
    have hhz := Finset.mem_inter.mp hz; have h1' := Finset.mem_inter.mp hhz.1; have h2' := Finset.mem_inter.mp hhz.2
    exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp (hHa_sub h1'.1)).1, (Finset.mem_inter.mp h1'.2).1⟩,
      (Finset.mem_inter.mp h2'.2).1⟩, (Finset.mem_inter.mp h1'.1).2⟩
  have k3 := k33_free_common_le_two hC6 hdisj ha hb hc hab hac hbc
  dsimp only [Hₐ, G_b, G_c, H] at s1 s2 s3 hun hi; omega

theorem u4_c0_shared_pair_c6 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hC6 : IsC6Free G) {U C₀ I₀ : Finset V} (hU_C : Disjoint U C₀) (hU_I : Disjoint U I₀)
    (hC_I : Disjoint C₀ I₀) {v₁ v₂ v₄ : V} (hv1 : v₁ ∈ U) (hv2 : v₂ ∈ U) (hv4 : v₄ ∈ U)
    (h12 : v₁ ≠ v₂) (h14 : v₁ ≠ v₄) (h24 : v₂ ≠ v₄) {c₀ : V} (hc0 : c₀ ∈ C₀)
    (hc1 : G.Adj v₁ c₀) (hc2 : G.Adj v₂ c₀)
    (h14_pos : 1 ≤ (G.neighborFinset v₁ ∩ G.neighborFinset v₄ ∩ I₀).card)
    (h24_pos : 2 ≤ (G.neighborFinset v₂ ∩ G.neighborFinset v₄ ∩ I₀).card) : False := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp h14_pos
  have ha' := Finset.mem_inter.mp ha; have ha14 := Finset.mem_inter.mp ha'.1
  obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne h24_pos a
  have hb' := Finset.mem_inter.mp hb; have hb24 := Finset.mem_inter.mp hb'.1
  have hUC : ∀ u ∈ U, u ≠ c₀ := fun u hu heq => Finset.disjoint_left.mp hU_C hu (heq ▸ hc0)
  have hUI : ∀ u ∈ U, ∀ x ∈ I₀, u ≠ x := fun u hu x hx heq => Finset.disjoint_left.mp hU_I hu (heq ▸ hx)
  have hcI : ∀ x ∈ I₀, c₀ ≠ x := fun x hx heq => Finset.disjoint_left.mp hC_I hc0 (heq ▸ hx)
  exact false_of_six_cycle_ld8 hC6 v₁ c₀ v₂ b v₄ a (hUC v₁ hv1) h12 (hUI v₁ hv1 b hb'.2) h14 (hUI v₁ hv1 a ha'.2)
    (hUC v₂ hv2).symm (hcI b hb'.2) (hUC v₄ hv4).symm (hcI a ha'.2) (hUI v₂ hv2 b hb'.2) h24 (hUI v₂ hv2 a ha'.2)
    (hUI v₄ hv4 b hb'.2).symm hba (hUI v₄ hv4 a ha'.2) hc1 hc2.symm ((mem_neighborFinset G v₂ b).mp hb24.1)
    ((mem_neighborFinset G v₄ b).mp hb24.2).symm ((mem_neighborFinset G v₄ a).mp ha14.2) ((mem_neighborFinset G v₁ a).mp ha14.1).symm

theorem u4_c0_p3_cx3_nbr {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hC6 : IsC6Free G) {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U C₀ I₀ : Finset V} (hU_C : Disjoint U C₀) (hU_I : Disjoint U I₀) (hC_I : Disjoint C₀ I₀)
    {p q r : V} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hC_eq : C₀ = {p, q, r})
    (hpq_H : (edgeInducedGraph G S hS.1).Adj p q) (hqr_H : (edgeInducedGraph G S hS.1).Adj q r)
    {u v : V} (huU : u ∈ U) (hvU : v ∈ U) (huv : u ≠ v) (hnuv : ¬G.Adj u v)
    (hu_cx3 : (G.neighborFinset u ∩ C₀).card = 3)
    (hHu2 : 2 ≤ ((edgeInducedGraph G S hS.1).neighborFinset u ∩ I₀).card)
    (hHv2 : 2 ≤ ((edgeInducedGraph G S hS.1).neighborFinset v ∩ I₀).card) : (G.neighborFinset v ∩ C₀).card = 1 ∧ G.Adj v q := by
  have hHG := edgeInducedGraph_le G S hS.1
  have hu_all : G.Adj u p ∧ G.Adj u q ∧ G.Adj u r := by
    have hC3 : C₀.card = 3 := by rw [hC_eq, Finset.card_insert_of_notMem (by simp [hpq, hpr]), Finset.card_pair hqr]
    have hsub : C₀ ⊆ G.neighborFinset u ∩ C₀ := (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hu_cx3, hC3])).symm.subset
    exact ⟨(mem_neighborFinset G u p).mp (Finset.mem_inter.mp (hsub (by rw [hC_eq]; simp))).1,
      (mem_neighborFinset G u q).mp (Finset.mem_inter.mp (hsub (by rw [hC_eq]; simp))).1,
      (mem_neighborFinset G u r).mp (Finset.mem_inter.mp (hsub (by rw [hC_eq]; simp))).1⟩
  have hzu : ∃ z, z ∈ G.neighborFinset u ∩ G.neighborFinset v ∩ I₀ := by
    have heq_int : (G.neighborFinset u ∩ I₀) ∩ (G.neighborFinset v ∩ I₀) = G.neighborFinset u ∩ G.neighborFinset v ∩ I₀ := by
      ext z; simp only [Finset.mem_inter]; tauto
    rcases u4_inter_of_miss_le_one hC6 hS huv hnuv (fun h => Finset.disjoint_left.mp hU_I huU h)
      (fun h => Finset.disjoint_left.mp hU_I hvU h) with h1 | h2 <;> · rw [← heq_int]; exact Finset.card_pos.mp (by omega)
  obtain ⟨z, hz⟩ := hzu; have hz' := Finset.mem_inter.mp hz; have hzuv := Finset.mem_inter.mp hz'.1
  have huz : G.Adj u z := (mem_neighborFinset G u z).mp hzuv.1; have hvz : G.Adj v z := (mem_neighborFinset G v z).mp hzuv.2
  have hUC : ∀ w ∈ U, ∀ c ∈ C₀, w ≠ c := fun w hw c hc heq => Finset.disjoint_left.mp hU_C hw (heq ▸ hc)
  have hUI : ∀ w ∈ U, ∀ x ∈ I₀, w ≠ x := fun w hw x hx heq => Finset.disjoint_left.mp hU_I hw (heq ▸ hx)
  have hCI : ∀ c ∈ C₀, ∀ x ∈ I₀, c ≠ x := fun c hc x hx heq => Finset.disjoint_left.mp hC_I hc (heq ▸ hx)
  have hpC : p ∈ C₀ := by rw [hC_eq]; simp
  have hqC : q ∈ C₀ := by rw [hC_eq]; simp
  have hrC : r ∈ C₀ := by rw [hC_eq]; simp
  have hnvp : ¬G.Adj v p := fun hvp => false_of_six_cycle_ld8 hC6 u r q p v z
    (hUC u huU r hrC) (hUC u huU q hqC) (hUC u huU p hpC) huv (hUI u huU z hz'.2)
    hqr.symm hpr.symm (hUC v hvU r hrC).symm (hCI r hrC z hz'.2) hpq.symm (hUC v hvU q hqC).symm (hCI q hqC z hz'.2)
    (hUC v hvU p hpC).symm (hCI p hpC z hz'.2) (hUI v hvU z hz'.2) hu_all.2.2 (hHG hqr_H).symm (hHG hpq_H).symm hvp.symm hvz huz.symm
  have hnvr : ¬G.Adj v r := fun hvr => false_of_six_cycle_ld8 hC6 u p q r v z
    (hUC u huU p hpC) (hUC u huU q hqC) (hUC u huU r hrC) huv (hUI u huU z hz'.2)
    hpq hpr (hUC v hvU p hpC).symm (hCI p hpC z hz'.2) hqr (hUC v hvU q hqC).symm (hCI q hqC z hz'.2)
    (hUC v hvU r hrC).symm (hCI r hrC z hz'.2) (hUI v hvU z hz'.2) hu_all.1 (hHG hpq_H) (hHG hqr_H) hvr.symm hvz huz.symm
  have hvq : G.Adj v q := by
    by_contra hnvq
    let H := edgeInducedGraph G S hS.1
    obtain ⟨y, hy, hyz⟩ := Finset.exists_mem_ne hHv2 z
    have hy' := Finset.mem_inter.mp hy
    have hvy_H : H.Adj v y := (mem_neighborFinset H v y).mp hy'.1
    have hvy : G.Adj v y := hHG hvy_H
    have hvy_S : s(v, y) ∈ S := (edgeInducedGraph_edgeFinset G S hS.1) ▸ H.mem_edgeFinset.mpr (H.mem_edgeSet.mpr hvy_H)
    have hpq_S : s(p, q) ∈ S := (edgeInducedGraph_edgeFinset G S hS.1) ▸ H.mem_edgeFinset.mpr (H.mem_edgeSet.mpr hpq_H)
    obtain ⟨q₁, q₂, hq1, hq2, hq⟩ := hS.2 s(v, y) hvy_S s(p, q) hpq_S
    have hq1' : q₁ = v ∨ q₁ = y := by simpa only [Sym2.mem_iff] using hq1
    have hq2' : q₂ = p ∨ q₂ = q := by simpa only [Sym2.mem_iff] using hq2
    have hypq : G.Adj y p ∨ G.Adj y q := by
      rcases hq with heq | hadj
      · have hqC : q₁ ∈ C₀ := by rw [heq]; rcases hq2' with rfl | rfl <;> assumption
        rcases hq1' with rfl | rfl
        · exact absurd hqC (Finset.disjoint_left.mp hU_C hvU)
        · exact absurd hqC (Finset.disjoint_right.mp hC_I hy'.2)
      · rcases hq1' with h1 | h1 <;> rcases hq2' with h2 | h2
        · exact absurd (h1 ▸ h2 ▸ hadj) hnvp
        · exact absurd (h1 ▸ h2 ▸ hadj) hnvq
        · exact Or.inl (h1 ▸ h2 ▸ hadj)
        · exact Or.inr (h1 ▸ h2 ▸ hadj)
    rcases hypq with hyp | hyq
    · exact false_of_six_cycle_ld8 hC6 u q p y v z
        (hUC u huU q hqC) (hUC u huU p hpC) (hUI u huU y hy'.2) huv (hUI u huU z hz'.2)
        hpq.symm (hCI q hqC y hy'.2) (hUC v hvU q hqC).symm (hCI q hqC z hz'.2)
        (hCI p hpC y hy'.2) (hUC v hvU p hpC).symm (hCI p hpC z hz'.2)
        (hUI v hvU y hy'.2).symm hyz (hUI v hvU z hz'.2)
        hu_all.2.1 (hHG hpq_H).symm hyp.symm hvy.symm hvz huz.symm
    · exact false_of_six_cycle_ld8 hC6 u p q y v z
        (hUC u huU p hpC) (hUC u huU q hqC) (hUI u huU y hy'.2) huv (hUI u huU z hz'.2)
        hpq (hCI p hpC y hy'.2) (hUC v hvU p hpC).symm (hCI p hpC z hz'.2)
        (hCI q hqC y hy'.2) (hUC v hvU q hqC).symm (hCI q hqC z hz'.2)
        (hUI v hvU y hy'.2).symm hyz (hUI v hvU z hz'.2)
        hu_all.1 (hHG hpq_H) hyq.symm hvy.symm hvz huz.symm
  have hsub1 : G.neighborFinset v ∩ C₀ = {q} := by
    ext w; simp only [Finset.mem_inter, hC_eq, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hw, hwp | hwq | hwr⟩
      · exact absurd ((mem_neighborFinset G v w).mp hw) (hwp ▸ hnvp)
      · exact hwq
      · exact absurd ((mem_neighborFinset G v w).mp hw) (hwr ▸ hnvr)
    · intro h; rw [h]; exact ⟨(mem_neighborFinset G v q).mpr hvq, Or.inr (Or.inl rfl)⟩
  exact ⟨by rw [hsub1, Finset.card_singleton], hvq⟩

theorem u4_c0_p3_d8_v0 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hC6 : IsC6Free G) (hdeg8 : ∀ v, G.degree v ≤ 8)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U C₀ I₀ : Finset V} (hU_C : Disjoint U C₀) (hU_I : Disjoint U I₀) (hC_I : Disjoint C₀ I₀)
    {p q r : V} (hpq : p ≠ q) (_hpr : p ≠ r) (hqr : q ≠ r) (hC_eq : C₀ = {p, q, r})
    (hpq_H : (edgeInducedGraph G S hS.1).Adj p q)
    (hqr_H : (edgeInducedGraph G S hS.1).Adj q r)
    {u v : V} (huU : u ∈ U) (hvU : v ∈ U) (huv : u ≠ v)
    (hu_cx2 : 2 ≤ (G.neighborFinset u ∩ C₀).card)
    (hv_cx0 : (G.neighborFinset v ∩ C₀).card = 0)
    (hHv7 : 7 ≤ ((edgeInducedGraph G S hS.1).neighborFinset v ∩ I₀).card)
    (hz2 : 2 ≤ (G.neighborFinset u ∩ G.neighborFinset v ∩ I₀).card) : False := by
  let H := edgeInducedGraph G S hS.1
  have hHG := edgeInducedGraph_le G S hS.1
  have hu_pr : ∃ a, (a = p ∨ a = r) ∧ G.Adj u a := by
    by_contra hnone; push Not at hnone
    have hsub : G.neighborFinset u ∩ C₀ ⊆ {q} := fun w hw => by
      have hw' := Finset.mem_inter.mp hw
      have hwC : w = p ∨ w = q ∨ w = r := by simpa [hC_eq] using hw'.2
      rcases hwC with hwp | hwq | hwr
      · exact absurd ((mem_neighborFinset G u w).mp hw'.1) (hnone w (Or.inl hwp))
      · rw [hwq]; exact Finset.mem_singleton_self q
      · exact absurd ((mem_neighborFinset G u w).mp hw'.1) (hnone w (Or.inr hwr))
    have := Finset.card_le_card hsub; simp at this; omega
  obtain ⟨a, ha_pr, hua⟩ := hu_pr
  have haC : a ∈ C₀ := by rw [hC_eq]; rcases ha_pr with hap | har; simp [hap]; simp [har]
  have haq_H : H.Adj a q := by rcases ha_pr with hap | har; exact hap ▸ hpq_H; exact har ▸ hqr_H.symm
  have haq_ne : a ≠ q := by rcases ha_pr with hap | har; exact hap ▸ hpq; exact har ▸ hqr.symm
  have hqC : q ∈ C₀ := by rw [hC_eq]; simp
  have ha_deg_I : (G.neighborFinset a ∩ I₀).card ≤ 6 := by
    have hdisj_aq : Disjoint (G.neighborFinset a ∩ I₀) ({u, q} : Finset V) := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      have hwI := (Finset.mem_inter.mp hw1).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw2
      rcases hw2 with hwu | hwq
      · exact Finset.disjoint_left.mp hU_I huU (hwu ▸ hwI)
      · exact Finset.disjoint_left.mp hC_I hqC (hwq ▸ hwI)
    have hsub : G.neighborFinset a ∩ I₀ ∪ ({u, q} : Finset V) ⊆ G.neighborFinset a := fun w hw => by
      rcases Finset.mem_union.mp hw with hw1 | hw2
      · exact (Finset.mem_inter.mp hw1).1
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hw2
        rcases hw2 with hwu | hwq
        · rw [hwu]; exact (mem_neighborFinset G a u).mpr hua.symm
        · rw [hwq]; exact (mem_neighborFinset G a q).mpr (hHG haq_H)
    have hcard_u := Finset.card_le_card hsub
    have huq : u ≠ q := fun h => Finset.disjoint_left.mp hU_C huU (h ▸ hqC)
    rw [Finset.card_union_of_disjoint hdisj_aq, Finset.card_pair huq,
      SimpleGraph.card_neighborFinset_eq_degree] at hcard_u
    have := hdeg8 a; omega
  have hdiff1 : 1 ≤ ((H.neighborFinset v ∩ I₀) \ (G.neighborFinset a ∩ I₀)).card := by
    have hs := Finset.card_sdiff_add_card_inter (H.neighborFinset v ∩ I₀) (G.neighborFinset a ∩ I₀)
    have hle : ((H.neighborFinset v ∩ I₀) ∩ (G.neighborFinset a ∩ I₀)).card ≤ (G.neighborFinset a ∩ I₀).card :=
      Finset.card_le_card Finset.inter_subset_right
    dsimp only [H] at hs hle ⊢; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hdiff1
  obtain ⟨z, hz, hzy⟩ := Finset.exists_mem_ne hz2 y
  have hyz : y ≠ z := hzy.symm
  have hz' := Finset.mem_inter.mp hz; have hzuv := Finset.mem_inter.mp hz'.1
  have hy_sd := Finset.mem_sdiff.mp hy; have hy' := Finset.mem_inter.mp hy_sd.1
  have hnya : ¬G.Adj y a := fun h => hy_sd.2 (Finset.mem_inter.mpr ⟨(mem_neighborFinset G a y).mpr h.symm, hy'.2⟩)
  have hnv0 : ∀ c ∈ C₀, ¬G.Adj v c := fun c hc hvc =>
    Finset.notMem_empty c ((Finset.card_eq_zero.mp hv_cx0) ▸ Finset.mem_inter.mpr ⟨(mem_neighborFinset G v c).mpr hvc, hc⟩)
  have hyq : G.Adj y q := by
    have hvy_H : H.Adj v y := (mem_neighborFinset H v y).mp hy'.1
    have hvy_S : s(v, y) ∈ S := (edgeInducedGraph_edgeFinset G S hS.1) ▸ H.mem_edgeFinset.mpr (H.mem_edgeSet.mpr hvy_H)
    have haq_S : s(a, q) ∈ S := (edgeInducedGraph_edgeFinset G S hS.1) ▸ H.mem_edgeFinset.mpr (H.mem_edgeSet.mpr haq_H)
    obtain ⟨q₁, q₂, hq1, hq2, hq⟩ := hS.2 s(v, y) hvy_S s(a, q) haq_S
    have hq1' : q₁ = v ∨ q₁ = y := by simpa only [Sym2.mem_iff] using hq1
    have hq2' : q₂ = a ∨ q₂ = q := by simpa only [Sym2.mem_iff] using hq2
    rcases hq with heq | hadj
    · have hqC2 : q₁ ∈ C₀ := by rw [heq]; rcases hq2' with rfl | rfl <;> assumption
      rcases hq1' with rfl | rfl
      · exact absurd hqC2 (Finset.disjoint_left.mp hU_C hvU)
      · exact absurd hqC2 (Finset.disjoint_right.mp hC_I hy'.2)
    · rcases hq1' with h1 | h1 <;> rcases hq2' with h2 | h2
      · exact absurd (h1 ▸ h2 ▸ hadj) (hnv0 a haC)
      · exact absurd (h1 ▸ h2 ▸ hadj) (hnv0 q hqC)
      · exact absurd (h1 ▸ h2 ▸ hadj) hnya
      · exact h1 ▸ h2 ▸ hadj
  have hUC : ∀ w ∈ U, ∀ c ∈ C₀, w ≠ c := fun w hw c hc heq => Finset.disjoint_left.mp hU_C hw (heq ▸ hc)
  have hUI : ∀ w ∈ U, ∀ x ∈ I₀, w ≠ x := fun w hw x hx heq => Finset.disjoint_left.mp hU_I hw (heq ▸ hx)
  have hCI : ∀ c ∈ C₀, ∀ x ∈ I₀, c ≠ x := fun c hc x hx heq => Finset.disjoint_left.mp hC_I hc (heq ▸ hx)
  exact false_of_six_cycle_ld8 hC6 u a q y v z (hUC u huU a haC) (hUC u huU q hqC) (hUI u huU y hy'.2) huv
    (hUI u huU z hz'.2) haq_ne (hCI a haC y hy'.2) (hUC v hvU a haC).symm (hCI a haC z hz'.2) (hCI q hqC y hy'.2)
    (hUC v hvU q hqC).symm (hCI q hqC z hz'.2) (hUI v hvU y hy'.2).symm hyz (hUI v hvU z hz'.2)
    hua (hHG haq_H) hyq.symm (hHG ((mem_neighborFinset H v y).mp hy'.1)).symm ((mem_neighborFinset G v z).mp hzuv.2)
    ((mem_neighborFinset G u z).mp hzuv.1).symm

theorem u4_three_indep_sum {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hC6 : IsC6Free G) {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U I₀ : Finset V} (hdisj : Disjoint U I₀) {u₁ u₂ u₃ : V}
    (hu1 : u₁ ∈ U) (hu2 : u₂ ∈ U) (hu3 : u₃ ∈ U) (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hn12 : ¬G.Adj u₁ u₂) (hn23 : ¬G.Adj u₂ u₃) (hn13 : ¬G.Adj u₁ u₃)
    (h11 : 5 ≤ ((edgeInducedGraph G S hS.1).neighborFinset u₁ ∩ I₀).card) (hH2 : 5 ≤ ((edgeInducedGraph G S hS.1).neighborFinset u₂ ∩ I₀).card)
    (hH3 : 5 ≤ ((edgeInducedGraph G S hS.1).neighborFinset u₃ ∩ I₀).card)
    (hex : ((G.neighborFinset u₁ \ (edgeInducedGraph G S hS.1).neighborFinset u₁) ∩ I₀).card +
      ((G.neighborFinset u₂ \ (edgeInducedGraph G S hS.1).neighborFinset u₂) ∩ I₀).card +
      ((G.neighborFinset u₃ \ (edgeInducedGraph G S hS.1).neighborFinset u₃) ∩ I₀).card + 13 ≤
      ((edgeInducedGraph G S hS.1).neighborFinset u₁ ∩ I₀).card + ((edgeInducedGraph G S hS.1).neighborFinset u₂ ∩ I₀).card +
      ((edgeInducedGraph G S hS.1).neighborFinset u₃ ∩ I₀).card) : False := by
  have huI : ∀ u ∈ U, u ∉ I₀ := fun u hu h => Finset.disjoint_left.mp hdisj hu h
  rcases u4_pair_miss_le_one hC6 hS h12 hn12 (huI u₁ hu1) (huI u₂ hu2) with a12 | a21 <;>
    rcases u4_pair_miss_le_one hC6 hS h23 hn23 (huI u₂ hu2) (huI u₃ hu3) with a23 | a32 <;>
    rcases u4_pair_miss_le_one hC6 hS h13 hn13 (huI u₁ hu1) (huI u₃ hu3) with a13 | a31
  · exact u4_two_out_arrow_contra hC6 hS hdisj hu1 hu2 hu3 h12 h13 h23 h11 a12 a13
  · have b3 := u4_miss_arrow_bound hC6 hS hdisj hu1 hu2 hu3 h12 h13 h23 a12 a31
    have b1 := u4_miss_arrow_bound hC6 hS hdisj hu2 hu3 hu1 h23 h12.symm h13.symm a23 a12
    have b2 := u4_miss_arrow_bound hC6 hS hdisj hu3 hu1 hu2 h13.symm h23.symm h12 a31 a23; omega
  · exact u4_two_out_arrow_contra hC6 hS hdisj hu1 hu2 hu3 h12 h13 h23 h11 a12 a13
  · exact u4_two_out_arrow_contra hC6 hS hdisj hu3 hu1 hu2 h13.symm h23.symm h12 hH3 a31 a32
  · exact u4_two_out_arrow_contra hC6 hS hdisj hu2 hu1 hu3 h12.symm h23 h13 hH2 a21 a23
  · exact u4_two_out_arrow_contra hC6 hS hdisj hu2 hu1 hu3 h12.symm h23 h13 hH2 a21 a23
  · have b2 := u4_miss_arrow_bound hC6 hS hdisj hu1 hu3 hu2 h13 h12 h23.symm a13 a21
    have b3 := u4_miss_arrow_bound hC6 hS hdisj hu2 hu1 hu3 h12.symm h23 h13 a21 a32
    have b1 := u4_miss_arrow_bound hC6 hS hdisj hu3 hu2 hu1 h23.symm h13.symm h12.symm a32 a13; omega
  · exact u4_two_out_arrow_contra hC6 hS hdisj hu3 hu1 hu2 h13.symm h23.symm h12 hH3 a31 a32

end LD8
