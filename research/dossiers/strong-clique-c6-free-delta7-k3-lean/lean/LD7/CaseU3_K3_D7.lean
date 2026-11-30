/-
  `LD7/CaseU3_K3_D7.lean`: Barrier 4 (`|U| = 3`, `Δ = 7`) `K₃`-in-`H - U` refutation
  (`PROOF_1D_D7.md` §5 Lemma D12) and shared `degIn_U_le_induce_edges_d7` helper.
-/

import LD7.CaseU2_D7
import LD8.CaseU3_Tools

namespace LD7

open scoped Classical
open SimpleGraph CCKP43 LD3 LD8

theorem degIn_U_le_induce_edges_d7 {V : Type*} [Fintype V] (H : SimpleGraph V)
    (U : Finset V) {u : V} (huU : u ∈ U) :
    (H.neighborFinset u ∩ U).card ≤ (H.induce (U : Set V)).edgeFinset.card := by
  let f : V → Sym2 (U : Set V) := fun w =>
    if hw : w ∈ U then s(⟨u, huU⟩, ⟨w, hw⟩) else s(⟨u, huU⟩, ⟨u, huU⟩)
  have hsub : (H.neighborFinset u ∩ U).image f ⊆ (H.induce (U : Set V)).edgeFinset := by
    intro e he
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
    have hw' := Finset.mem_inter.mp hw
    dsimp only [f]; rw [dif_pos hw'.2, mem_edgeFinset, mem_edgeSet, induce_adj]
    exact (H.mem_neighborFinset u w).mp hw'.1
  rw [← Finset.card_image_of_injOn (s := H.neighborFinset u ∩ U) (f := f) (fun w₁ hw1 w₂ hw2 heq => by
    have hw1U : w₁ ∈ U := (Finset.mem_inter.mp (Finset.mem_coe.mp hw1)).2
    have hw2U : w₂ ∈ U := (Finset.mem_inter.mp (Finset.mem_coe.mp hw2)).2
    dsimp only [f] at heq
    rw [dif_pos hw1U, dif_pos hw2U, Sym2.eq_iff] at heq
    rcases heq with ⟨_, h12⟩ | ⟨h1, h2⟩
    · exact congrArg Subtype.val h12
    · exact (congrArg Subtype.val h2).trans (congrArg Subtype.val h1))]
  exact Finset.card_le_card hsub

private lemma u3_k3_clique_G {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hC6 : IsC6Free G) {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U T₀ : Finset V} (hdisj : Disjoint U T₀) (hT0 : T₀.card = 3)
    (hT0_adj : ∀ x ∈ T₀, ∀ y ∈ T₀, x ≠ y → (edgeInducedGraph G S hS.1).Adj x y)
    {u₁ u₂ u₃ : V} (hu1 : u₁ ∈ U) (hu2 : u₂ ∈ U) (hu3 : u₃ ∈ U)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hI : ∀ u ∈ U, 2 ≤ ((edgeInducedGraph G S hS.1).neighborFinset u ∩ ((Finset.univ \ U) \ T₀)).card) :
    G.Adj u₁ u₂ ∧ G.Adj u₁ u₃ ∧ G.Adj u₂ u₃ := by
  obtain ⟨a₁, a₂, a₃, ha12, ha13, ha23, hT0_eq⟩ := Finset.card_eq_three.mp hT0
  have ha1 : a₁ ∈ T₀ := by rw [hT0_eq]; simp
  have ha2 : a₂ ∈ T₀ := by rw [hT0_eq]; simp
  have ha3 : a₃ ∈ T₀ := by rw [hT0_eq]; simp
  have f1 : u₁ ∈ U.filter (fun u => 2 ≤ ((edgeInducedGraph G S hS.1).neighborFinset u ∩ ((Finset.univ \ U) \ T₀)).card) :=
    Finset.mem_filter.mpr ⟨hu1, hI u₁ hu1⟩
  have f2 : u₂ ∈ U.filter (fun u => 2 ≤ ((edgeInducedGraph G S hS.1).neighborFinset u ∩ ((Finset.univ \ U) \ T₀)).card) :=
    Finset.mem_filter.mpr ⟨hu2, hI u₂ hu2⟩
  have f3 : u₃ ∈ U.filter (fun u => 2 ≤ ((edgeInducedGraph G S hS.1).neighborFinset u ∩ ((Finset.univ \ U) \ T₀)).card) :=
    Finset.mem_filter.mpr ⟨hu3, hI u₃ hu3⟩
  have e12 := hT0_adj a₁ ha1 a₂ ha2 ha12
  have e23 := hT0_adj a₂ ha2 a₃ ha3 ha23
  have e31 := hT0_adj a₃ ha3 a₁ ha1 ha13.symm
  exact ⟨LD10.u4_k3_claimC_Uge2_clique hS hC6 hdisj ha12 ha13 ha23 hT0_eq e12 e23 e31 f1 f2 h12,
    LD10.u4_k3_claimC_Uge2_clique hS hC6 hdisj ha12 ha13 ha23 hT0_eq e12 e23 e31 f1 f3 h13,
    LD10.u4_k3_claimC_Uge2_clique hS hC6 hdisj ha12 ha13 ha23 hT0_eq e12 e23 e31 f2 f3 h23⟩

/-- **Lemma D12 (`PROOF_1D_D7.md` §5):** If `|U| = 3`, `Δ = 7`, `26 ≤ |S|`,
    `e(H - U) ≤ 6`, and `H - U` contains a triangle `T₀`, we reach a contradiction. -/
theorem u3_k3_sub_contra_d7 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hdeg7 : ∀ v : V, G.degree v ≤ 7) (hC6 : IsC6Free G)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U T₀ : Finset V} (hU : U.card = 3) (hdisj : Disjoint U T₀) (hT0 : T₀.card = 3)
    (hT0_adj : ∀ x ∈ T₀, ∀ y ∈ T₀, x ≠ y → (edgeInducedGraph G S hS.1).Adj x y)
    (hS_lb : 26 ≤ S.card)
    (hdel6 : (delGraph (edgeInducedGraph G S hS.1) U).edgeFinset.card ≤ 6) : False := by
  let H := edgeInducedGraph G S hS.1
  have hHG := edgeInducedGraph_le G S hS.1
  obtain ⟨u₁, u₂, u₃, hu12, hu13, hu23, hU_eq⟩ := Finset.card_eq_three.mp hU
  have hu1 : u₁ ∈ U := by rw [hU_eq]; simp
  have hu2 : u₂ ∈ U := by rw [hU_eq]; simp
  have hu3 : u₃ ∈ U := by rw [hU_eq]; simp
  have hS_eq : S.card = H.edgeFinset.card := congrArg Finset.card (edgeInducedGraph_edgeFinset G S hS.1).symm
  have hsplit := card_edgeFinset_add_induce_eq H U
  have hsumU : ∑ u ∈ U, H.degree u = H.degree u₁ + H.degree u₂ + H.degree u₃ := by
    rw [hU_eq, Finset.sum_insert (by simp [hu12, hu13]), Finset.sum_pair hu23]; omega
  have h1 : H.degree u₁ ≤ 7 := (edgeInducedGraph_degree_le G S hS.1 u₁).trans (hdeg7 u₁)
  have h2 : H.degree u₂ ≤ 7 := (edgeInducedGraph_degree_le G S hS.1 u₂).trans (hdeg7 u₂)
  have h3 : H.degree u₃ ≤ 7 := (edgeInducedGraph_degree_le G S hS.1 u₃).trans (hdeg7 u₃)
  change (delGraph H U).edgeFinset.card ≤ 6 at hdel6
  have heU_le1 : (H.induce (U : Set V)).edgeFinset.card ≤ 1 := by omega
  have hdeg_ge6 : ∀ u ∈ U, 6 + (H.induce (U : Set V)).edgeFinset.card ≤ H.degree u := fun u hu => by
    have hu' : u = u₁ ∨ u = u₂ ∨ u = u₃ := by simpa [hU_eq] using hu
    rcases hu' with rfl | rfl | rfl <;> omega
  have hI_ge2 : ∀ u ∈ U, 2 ≤ (H.neighborFinset u ∩ ((Finset.univ \ U) \ T₀)).card := fun u hu => by
    have hsub : H.neighborFinset u ⊆
        (H.neighborFinset u ∩ U) ∪ (H.neighborFinset u ∩ T₀) ∪ (H.neighborFinset u ∩ ((Finset.univ \ U) \ T₀)) :=
      fun w hw => by
        by_cases hwU : w ∈ U
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hwU⟩))
        · by_cases hwT : w ∈ T₀
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, hwT⟩))
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
              ⟨hw, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwU⟩, hwT⟩⟩)
    have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hT_le : (H.neighborFinset u ∩ T₀).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_right).trans hT0.le
    have hU_le := degIn_U_le_induce_edges_d7 H U hu
    have h6 := hdeg_ge6 u hu
    rw [H.card_neighborFinset_eq_degree] at hc
    omega
  obtain ⟨e12, e13, e23⟩ := u3_k3_clique_G hC6 hS hdisj hT0 hT0_adj hu1 hu2 hu3 hu12 hu13 hu23 hI_ge2
  have hex_u0 : ∃ u₀ ∈ U, (H.neighborFinset u₀ ∩ U).card = 0 := by
    have hs := sum_degIn_eq_twice_card_induce H U
    have hsum_in : ∑ u ∈ U, (H.neighborFinset u ∩ U).card ≤ 2 := by omega
    conv_lhs at hsum_in => arg 1; rw [hU_eq]
    rw [Finset.sum_insert (by simp [hu12, hu13]), Finset.sum_pair hu23] at hsum_in
    by_cases z1 : (H.neighborFinset u₁ ∩ U).card = 0
    · exact ⟨u₁, hu1, z1⟩
    · by_cases z2 : (H.neighborFinset u₂ ∩ U).card = 0
      · exact ⟨u₂, hu2, z2⟩
      · exact ⟨u₃, hu3, by omega⟩
  obtain ⟨u₀, hu0U, hu0_in0⟩ := hex_u0
  have hG_U2 : 2 ≤ (G.neighborFinset u₀ ∩ U).card := by
    have hu' : u₀ = u₁ ∨ u₀ = u₂ ∨ u₀ = u₃ := by simpa [hU_eq] using hu0U
    rcases hu' with h | h | h <;> rw [h]
    · have hsub : ({u₂, u₃} : Finset V) ⊆ G.neighborFinset u₁ ∩ U := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e12, hu2⟩
        · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e13, hu3⟩
      simpa [Finset.card_pair hu23] using Finset.card_le_card hsub
    · have hsub : ({u₁, u₃} : Finset V) ⊆ G.neighborFinset u₂ ∩ U := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e12.symm, hu1⟩
        · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e23, hu3⟩
      simpa [Finset.card_pair hu13] using Finset.card_le_card hsub
    · have hsub : ({u₁, u₂} : Finset V) ⊆ G.neighborFinset u₃ ∩ U := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e13.symm, hu1⟩
        · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e23.symm, hu2⟩
      simpa [Finset.card_pair hu12] using Finset.card_le_card hsub
  have hG_out6 : 6 ≤ (G.neighborFinset u₀ \ U).card := by
    have hHu0 : H.neighborFinset u₀ ⊆ G.neighborFinset u₀ \ U := fun w hw => by
      refine Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u₀ w).mpr (hHG ((H.mem_neighborFinset u₀ w).mp hw)), ?_⟩
      intro hwU
      have hm : w ∈ H.neighborFinset u₀ ∩ U := Finset.mem_inter.mpr ⟨hw, hwU⟩
      rw [Finset.card_eq_zero.mp hu0_in0] at hm; exact Finset.notMem_empty _ hm
    have h6 := hdeg_ge6 u₀ hu0U
    have hle := Finset.card_le_card hHu0
    rw [H.card_neighborFinset_eq_degree] at hle
    omega
  have hsplitG := Finset.card_inter_add_card_sdiff (G.neighborFinset u₀) U
  rw [G.card_neighborFinset_eq_degree] at hsplitG
  have := hdeg7 u₀
  omega

end LD7