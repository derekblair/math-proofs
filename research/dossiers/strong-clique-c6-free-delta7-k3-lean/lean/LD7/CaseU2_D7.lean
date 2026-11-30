/-
  `LD7/CaseU2_D7.lean`: Barrier 3 (`|U| = 2`, `Δ = 7`) full refutation (`PROOF_1D_D7.md` §4 Lemma D11).
  Imports `LD7.CaseU2_Comp_D7` and `LD10.CaseU4_K3` (`PLAN_1D.md` module DAG).
-/

import LD7.CaseU2_Comp_D7
import LD10.CaseU4_K3

namespace LD7

open scoped Classical
open SimpleGraph CCKP43 LD3 LD8

private lemma k4_cap_one_in_extR3 {V : Type*} [Fintype V] (H : SimpleGraph V)
    (hExt : IsExtR3Free H) {Q : Finset V} (hQ4 : Q.card = 4)
    (hQK4 : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → H.Adj x y)
    {u : V} (huQ : u ∉ Q) :
    (H.neighborFinset u ∩ Q).card ≤ 1 := by
  by_contra hgt1
  have h5 : (insert u Q).card = 5 := by rw [Finset.card_insert_of_notMem huQ, hQ4]
  obtain ⟨w₁, hw1, w₂, hw2, hw12⟩ := Finset.one_lt_card.mp (by omega : 1 < (H.neighborFinset u ∩ Q).card)
  have hq_e : (H.induce (Q : Set V)).edgeFinset.card = 6 := by
    have hs6 := sum_degIn_eq_twice_card_induce H Q
    have h3all : ∀ w ∈ Q, (H.neighborFinset w ∩ Q).card = 3 := fun w hw => by
      have heq : H.neighborFinset w ∩ Q = Q.erase w := by
        ext z; simp only [Finset.mem_inter, H.mem_neighborFinset, Finset.mem_erase]
        exact ⟨fun ⟨ha, hz⟩ => ⟨(H.ne_of_adj ha).symm, hz⟩,
          fun ⟨hzw, hz⟩ => ⟨hQK4 w hw z hz hzw.symm, hz⟩⟩
      rw [heq, Finset.card_erase_of_mem hw, hQ4]
    rw [Finset.sum_congr rfl h3all, Finset.sum_const_nat (fun _ _ => rfl), hQ4] at hs6; omega
  let Q' : Finset V := insert u Q
  let ιQ : Q → Q' := fun z => ⟨z.1, Finset.mem_insert_of_mem z.2⟩
  have hιQ_inj : Function.Injective ιQ := fun _ _ h => Subtype.ext (congrArg (fun z : Q' => z.1) h)
  let E6 := (H.induce (Q : Set V)).edgeFinset.image (Sym2.map ιQ)
  let e₁ : Sym2 Q' := s(⟨u, Finset.mem_insert_self _ _⟩, ⟨w₁, Finset.mem_insert_of_mem (Finset.mem_inter.mp hw1).2⟩)
  let e₂ : Sym2 Q' := s(⟨u, Finset.mem_insert_self _ _⟩, ⟨w₂, Finset.mem_insert_of_mem (Finset.mem_inter.mp hw2).2⟩)
  have he_not_E6 : ∀ w (hw : w ∈ H.neighborFinset u ∩ Q),
      (s(⟨u, Finset.mem_insert_self _ _⟩, ⟨w, Finset.mem_insert_of_mem (Finset.mem_inter.mp hw).2⟩) :
        Sym2 Q') ∉ E6 := fun w _ h => by
    obtain ⟨e, _, he_eq⟩ := Finset.mem_image.mp h
    induction e using Sym2.ind with | _ a b =>
      rw [Sym2.map_mk, Sym2.eq_iff] at he_eq
      rcases he_eq with ⟨ha, _⟩ | ⟨_, hb⟩
      · have h := congrArg (fun z : Q' => z.1) ha
        dsimp only [ιQ] at h
        exact huQ (by rw [← h]; exact a.2)
      · have h := congrArg (fun z : Q' => z.1) hb
        dsimp only [ιQ] at h
        exact huQ (by rw [← h]; exact b.2)
  have he12 : e₁ ≠ e₂ := fun h => by
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, hbw⟩ | ⟨h1, _⟩
    · exact hw12 (congrArg (fun z : Q' => z.1) hbw)
    · have h' := congrArg (fun z : Q' => z.1) h1
      dsimp only [Q'] at h'
      exact huQ (by rw [h']; exact (Finset.mem_inter.mp hw2).2)
  have hsub8 : insert e₁ (insert e₂ E6) ⊆ (H.induce (Q' : Set V)).edgeFinset := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj]
      exact (H.mem_neighborFinset u w₁).mp (Finset.mem_inter.mp hw1).1
    · rcases Finset.mem_insert.mp he' with rfl | he6
      · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj]
        exact (H.mem_neighborFinset u w₂).mp (Finset.mem_inter.mp hw2).1
      · obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp he6
        induction e0 using Sym2.ind with | _ a b =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he0
          rw [Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj]
          exact he0
  have hc := Finset.card_le_card hsub8
  rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, not_or]; exact ⟨he12, he_not_E6 w₁ hw1⟩),
    Finset.card_insert_of_notMem (he_not_E6 w₂ hw2),
    Finset.card_image_of_injective _ (Sym2.map.injective hιQ_inj), hq_e] at hc
  dsimp only [Q'] at hc
  have h7_ext := (hExt (insert u Q) h5).1
  omega

private lemma deg7_split_arith {s eU d1 d2 dC : ℕ} (hs : 26 ≤ s)
    (hsp : s + eU = d1 + d2 + dC) (hd1 : d1 ≤ 7) (hd2 : d2 ≤ 7) (hC : dC = 12) :
    d1 = 7 ∧ d2 = 7 ∧ eU = 0 := by omega

private lemma k4dotk4_nbhd_i0_ge5 {V : Type*} [Fintype V] (H : SimpleGraph V)
    (hExt : IsExtR3Free H) {U C₀ : Finset V} (hdisj : Disjoint U C₀)
    {u₁ u₂ : V} (hU_eq : U = {u₁, u₂}) (hno_u12 : ¬ H.Adj u₁ u₂)
    (hd1_eq7 : H.degree u₁ = 7) (hd2_eq7 : H.degree u₂ = 7)
    {x : V} {T₁ T₂ : Finset V} (hxC : x ∈ C₀) (hxT1 : x ∉ T₁) (hxT2 : x ∉ T₂)
    (hT1_sub : T₁ ⊆ C₀) (hT2_sub : T₂ ⊆ C₀) (hT1_card : T₁.card = 3) (hT2_card : T₂.card = 3)
    (hC0_eq : C₀ = insert x (T₁ ∪ T₂))
    (hxadj1 : ∀ u ∈ T₁, H.Adj x u) (hxadj2 : ∀ u ∈ T₂, H.Adj x u)
    (hk1 : ∀ u ∈ T₁, ∀ v ∈ T₁, u ≠ v → H.Adj u v)
    (hk2 : ∀ u ∈ T₂, ∀ v ∈ T₂, u ≠ v → H.Adj u v) :
    ∀ u ∈ U, 5 ≤ (H.neighborFinset u ∩ ((Finset.univ \ U) \ C₀)).card := by
  let Q₁ := insert x T₁
  let Q₂ := insert x T₂
  have hQ1_cap : ∀ u ∈ U, (H.neighborFinset u ∩ Q₁).card ≤ 1 := fun u hu =>
    k4_cap_one_in_extR3 H hExt (by rw [Finset.card_insert_of_notMem hxT1, hT1_card])
      (fun a ha b hb hab => by
        rcases Finset.mem_insert.mp ha with rfl | ha1 <;> rcases Finset.mem_insert.mp hb with rfl | hb1
        · exact absurd rfl hab
        · exact hxadj1 b hb1
        · exact (hxadj1 a ha1).symm
        · exact hk1 a ha1 b hb1 hab)
      (fun h => Finset.disjoint_left.mp hdisj hu
        ((Finset.mem_insert.mp h).elim (fun hx => hx ▸ hxC) (fun hw => hT1_sub hw)))
  have hQ2_cap : ∀ u ∈ U, (H.neighborFinset u ∩ Q₂).card ≤ 1 := fun u hu =>
    k4_cap_one_in_extR3 H hExt (by rw [Finset.card_insert_of_notMem hxT2, hT2_card])
      (fun a ha b hb hab => by
        rcases Finset.mem_insert.mp ha with rfl | ha2 <;> rcases Finset.mem_insert.mp hb with rfl | hb2
        · exact absurd rfl hab
        · exact hxadj2 b hb2
        · exact (hxadj2 a ha2).symm
        · exact hk2 a ha2 b hb2 hab)
      (fun h => Finset.disjoint_left.mp hdisj hu
        ((Finset.mem_insert.mp h).elim (fun hx => hx ▸ hxC) (fun hw => hT2_sub hw)))
  have hC0_cap : ∀ u ∈ U, (H.neighborFinset u ∩ C₀).card ≤ 2 := fun u hu => by
    have hsub : H.neighborFinset u ∩ C₀ ⊆ (H.neighborFinset u ∩ Q₁) ∪ (H.neighborFinset u ∩ Q₂) := fun w hw => by
      have hw' := Finset.mem_inter.mp hw
      rw [hC0_eq] at hw'
      rcases Finset.mem_insert.mp hw'.2 with rfl | hw12
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw'.1, Finset.mem_insert_self _ _⟩)
      · rcases Finset.mem_union.mp hw12 with hw1 | hw2
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw'.1, Finset.mem_insert_of_mem hw1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw'.1, Finset.mem_insert_of_mem hw2⟩)
    have h1 := hQ1_cap u hu; have h2 := hQ2_cap u hu
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  intro u hu
  have hsub : H.neighborFinset u ⊆ (H.neighborFinset u ∩ C₀) ∪ (H.neighborFinset u ∩ ((Finset.univ \ U) \ C₀)) := fun w hw => by
    have hwU : w ∉ U := fun h => by
      rw [hU_eq] at h hu
      have hadj := (H.mem_neighborFinset u w).mp hw
      rcases Finset.mem_insert.mp hu with hu1 | hu'
      · rcases Finset.mem_insert.mp h with hw1 | hw'
        · rw [hu1, hw1] at hadj; exact H.loopless.irrefl u₁ hadj
        · rw [hu1, Finset.mem_singleton.mp hw'] at hadj; exact hno_u12 hadj
      · have hu2 := Finset.mem_singleton.mp hu'
        rcases Finset.mem_insert.mp h with hw1 | hw'
        · rw [hu2, hw1] at hadj; exact hno_u12 hadj.symm
        · rw [hu2, Finset.mem_singleton.mp hw'] at hadj; exact H.loopless.irrefl u₂ hadj
    by_cases hwC : w ∈ C₀
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hwC⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
        ⟨hw, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwU⟩, hwC⟩⟩)
  have hcard_u : (H.neighborFinset u).card = 7 := by
    rw [H.card_neighborFinset_eq_degree]
    rcases Finset.mem_insert.mp (hU_eq ▸ hu) with rfl | hu'
    · exact hd1_eq7
    · rw [Finset.mem_singleton.mp hu']; exact hd2_eq7
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := hC0_cap u hu; omega

private lemma k4dotk4_deg7_h_split {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hdeg7 : ∀ v : V, G.degree v ≤ 7) {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U C₀ : Finset V} (hU : U.card = 2) (hS_lb : 26 ≤ S.card)
    (hC0_edges : ((edgeInducedGraph G S hS.1).induce (C₀ : Set V)).edgeFinset.card = 12)
    (hdel_eq : (delGraph (edgeInducedGraph G S hS.1) U).edgeFinset.card =
      ((edgeInducedGraph G S hS.1).induce (C₀ : Set V)).edgeFinset.card) :
    ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ U = {u₁, u₂} ∧
      (edgeInducedGraph G S hS.1).degree u₁ = 7 ∧
      (edgeInducedGraph G S hS.1).degree u₂ = 7 ∧
      ¬ (edgeInducedGraph G S hS.1).Adj u₁ u₂ := by
  obtain ⟨u₁, u₂, hu12, hU_eq⟩ := Finset.card_eq_two.mp hU
  have hu1U : u₁ ∈ U := hU_eq ▸ Finset.mem_insert_self _ _
  have hu2U : u₂ ∈ U := hU_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hS_eq : S.card = (edgeInducedGraph G S hS.1).edgeFinset.card :=
    congrArg Finset.card (edgeInducedGraph_edgeFinset G S hS.1).symm
  have hsplit := card_edgeFinset_add_induce_eq (edgeInducedGraph G S hS.1) U
  have hsum_degU : ∑ u ∈ U, (edgeInducedGraph G S hS.1).degree u =
      (edgeInducedGraph G S hS.1).degree u₁ + (edgeInducedGraph G S hS.1).degree u₂ := by
    rw [hU_eq, Finset.sum_pair hu12]
  have hd1_le : (edgeInducedGraph G S hS.1).degree u₁ ≤ 7 :=
    (edgeInducedGraph_degree_le G S hS.1 u₁).trans (hdeg7 u₁)
  have hd2_le : (edgeInducedGraph G S hS.1).degree u₂ ≤ 7 :=
    (edgeInducedGraph_degree_le G S hS.1 u₂).trans (hdeg7 u₂)
  rw [← hS_eq, hsum_degU, hdel_eq] at hsplit
  obtain ⟨hd1_eq7, hd2_eq7, hU_e0⟩ := deg7_split_arith hS_lb hsplit hd1_le hd2_le hC0_edges
  have hno_u12 : ¬ (edgeInducedGraph G S hS.1).Adj u₁ u₂ := fun hadj => by
    have hm : s(⟨u₁, hu1U⟩, ⟨u₂, hu2U⟩) ∈ ((edgeInducedGraph G S hS.1).induce (U : Set V)).edgeFinset := by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj]; exact hadj
    rw [Finset.card_eq_zero.mp hU_e0] at hm; exact Finset.notMem_empty _ hm
  exact ⟨u₁, u₂, hu12, hU_eq, hd1_eq7, hd2_eq7, hno_u12⟩

private lemma k4dotk4_ld10_witnesses {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hC6 : IsC6Free G) {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U C₀ T₁ T₂ : Finset V} (hdisj : Disjoint U C₀)
    {u₁ u₂ : V} (hu12 : u₁ ≠ u₂) (hu1U : u₁ ∈ U) (hu2U : u₂ ∈ U)
    (hT1_sub : T₁ ⊆ C₀) (hT2_sub : T₂ ⊆ C₀) (hT1_card : T₁.card = 3) (hT2_card : T₂.card = 3)
    (hk1 : ∀ u ∈ T₁, ∀ v ∈ T₁, u ≠ v → (edgeInducedGraph G S hS.1).Adj u v)
    (hk2 : ∀ u ∈ T₂, ∀ v ∈ T₂, u ≠ v → (edgeInducedGraph G S hS.1).Adj u v)
    (hI0_ge5 : ∀ u ∈ U, 5 ≤ ((edgeInducedGraph G S hS.1).neighborFinset u ∩ ((Finset.univ \ U) \ C₀)).card) :
    ∃ t₁ t₂ : V, t₁ ∈ T₁ ∧ t₂ ∈ T₂ ∧
      G.Adj u₁ u₂ ∧ G.Adj u₁ t₁ ∧ G.Adj u₁ t₂ := by
  obtain ⟨a₁, a₂, a₃, ha12, ha13, ha23, hT1_eq⟩ := Finset.card_eq_three.mp hT1_card
  obtain ⟨b₁, b₂, b₃, hb12, hb13, hb23, hT2_eq⟩ := Finset.card_eq_three.mp hT2_card
  have ha1T : a₁ ∈ T₁ := by rw [hT1_eq]; simp
  have ha2T : a₂ ∈ T₁ := by rw [hT1_eq]; simp
  have ha3T : a₃ ∈ T₁ := by rw [hT1_eq]; simp
  have hb1T : b₁ ∈ T₂ := by rw [hT2_eq]; simp
  have hb2T : b₂ ∈ T₂ := by rw [hT2_eq]; simp
  have hb3T : b₃ ∈ T₂ := by rw [hT2_eq]; simp
  have hdisj_UT1 : Disjoint U T₁ := Finset.disjoint_left.mpr fun _ hwU hw1 =>
    Finset.disjoint_left.mp hdisj hwU (hT1_sub hw1)
  have hdisj_UT2 : Disjoint U T₂ := Finset.disjoint_left.mpr fun _ hwU hw2 =>
    Finset.disjoint_left.mp hdisj hwU (hT2_sub hw2)
  have h_sub_I1 : (Finset.univ \ U) \ C₀ ⊆ (Finset.univ \ U) \ T₁ := fun _ hw =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw).1, fun ht => (Finset.mem_sdiff.mp hw).2 (hT1_sub ht)⟩
  have h_sub_I2 : (Finset.univ \ U) \ C₀ ⊆ (Finset.univ \ U) \ T₂ := fun _ hw =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw).1, fun ht => (Finset.mem_sdiff.mp hw).2 (hT2_sub ht)⟩
  have hu1_T1_2 : 2 ≤ ((edgeInducedGraph G S hS.1).neighborFinset u₁ ∩ ((Finset.univ \ U) \ T₁)).card :=
    (le_trans (by omega) (hI0_ge5 u₁ hu1U)).trans
      (Finset.card_le_card (Finset.inter_subset_inter Finset.Subset.rfl h_sub_I1))
  have hu2_T1_2 : 2 ≤ ((edgeInducedGraph G S hS.1).neighborFinset u₂ ∩ ((Finset.univ \ U) \ T₁)).card :=
    (le_trans (by omega) (hI0_ge5 u₂ hu2U)).trans
      (Finset.card_le_card (Finset.inter_subset_inter Finset.Subset.rfl h_sub_I1))
  have hu1_T2_2 : 2 ≤ ((edgeInducedGraph G S hS.1).neighborFinset u₁ ∩ ((Finset.univ \ U) \ T₂)).card :=
    (le_trans (by omega) (hI0_ge5 u₁ hu1U)).trans
      (Finset.card_le_card (Finset.inter_subset_inter Finset.Subset.rfl h_sub_I2))
  have hG12 : G.Adj u₁ u₂ := LD10.u4_k3_claimC_Uge2_clique hS hC6 hdisj_UT1 ha12 ha13 ha23 hT1_eq
    (hk1 a₁ ha1T a₂ ha2T ha12) (hk1 a₂ ha2T a₃ ha3T ha23) (hk1 a₃ ha3T a₁ ha1T ha13.symm)
    (Finset.mem_filter.mpr ⟨hu1U, hu1_T1_2⟩) (Finset.mem_filter.mpr ⟨hu2U, hu2_T1_2⟩) hu12
  obtain ⟨t₁, ht₁⟩ := LD10.u4_k3_claimA_nonempty_C0_nbr hS hC6 hdisj_UT1 ha12 ha13 ha23 hT1_eq
    (hk1 a₁ ha1T a₂ ha2T ha12) (hk1 a₂ ha2T a₃ ha3T ha23) (hk1 a₃ ha3T a₁ ha1T ha13.symm)
    hu1U hu1_T1_2
  obtain ⟨t₂, ht₂⟩ := LD10.u4_k3_claimA_nonempty_C0_nbr hS hC6 hdisj_UT2 hb12 hb13 hb23 hT2_eq
    (hk2 b₁ hb1T b₂ hb2T hb12) (hk2 b₂ hb2T b₃ hb3T hb23) (hk2 b₃ hb3T b₁ hb1T hb13.symm)
    hu1U hu1_T2_2
  exact ⟨t₁, t₂, (Finset.mem_inter.mp ht₁).2, (Finset.mem_inter.mp ht₂).2,
    hG12, (G.mem_neighborFinset u₁ t₁).mp (Finset.mem_inter.mp ht₁).1,
    (G.mem_neighborFinset u₁ t₂).mp (Finset.mem_inter.mp ht₂).1⟩

private lemma k4dotk4_gi0_ge5 {V : Type*} [Fintype V] (G H : SimpleGraph V) (hH_le : H ≤ G)
    {u₁ : V} {I₀ : Finset V} (hI0 : 5 ≤ (H.neighborFinset u₁ ∩ I₀).card) :
    5 ≤ (G.neighborFinset u₁ ∩ I₀).card := by
  refine hI0.trans (Finset.card_le_card fun z hz => ?_)
  have hz' := Finset.mem_inter.mp hz
  exact Finset.mem_inter.mpr
    ⟨(G.mem_neighborFinset u₁ z).mpr (hH_le ((H.mem_neighborFinset u₁ z).mp hz'.1)), hz'.2⟩

private lemma k4dotk4_deg_gt7_contra {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hdeg7 : ∀ v : V, G.degree v ≤ 7) {I₀ : Finset V} {u₁ u₂ t₁ t₂ : V}
    (hu2t1 : u₂ ≠ t₁) (hu2t2 : u₂ ≠ t₂) (ht12 : t₁ ≠ t₂)
    (hu2I : u₂ ∉ I₀) (ht1I : t₁ ∉ I₀) (ht2I : t₂ ∉ I₀)
    (hG12 : G.Adj u₁ u₂) (hGt1 : G.Adj u₁ t₁) (hGt2 : G.Adj u₁ t₂)
    (h5 : 5 ≤ (G.neighborFinset u₁ ∩ I₀).card) : False := by
  have hsub3 : insert u₂ (insert t₁ (insert t₂ (G.neighborFinset u₁ ∩ I₀))) ⊆ G.neighborFinset u₁ := fun w hw => by
    rcases Finset.mem_insert.mp hw with hwu2 | hw1
    · rw [hwu2]; exact (G.mem_neighborFinset u₁ u₂).mpr hG12
    · rcases Finset.mem_insert.mp hw1 with hwt1 | hw2
      · rw [hwt1]; exact (G.mem_neighborFinset u₁ t₁).mpr hGt1
      · rcases Finset.mem_insert.mp hw2 with hwt2 | hwI
        · rw [hwt2]; exact (G.mem_neighborFinset u₁ t₂).mpr hGt2
        · exact (Finset.mem_inter.mp hwI).1
  have hu2_n1 : u₂ ∉ insert t₁ (insert t₂ (G.neighborFinset u₁ ∩ I₀)) := fun h => by
    rcases Finset.mem_insert.mp h with h1 | h'
    · exact hu2t1 h1
    · rcases Finset.mem_insert.mp h' with h2 | hI
      · exact hu2t2 h2
      · exact hu2I (Finset.mem_inter.mp hI).2
  have ht1_n2 : t₁ ∉ insert t₂ (G.neighborFinset u₁ ∩ I₀) := fun h => by
    rcases Finset.mem_insert.mp h with h12 | hI
    · exact ht12 h12
    · exact ht1I (Finset.mem_inter.mp hI).2
  have ht2_nI : t₂ ∉ G.neighborFinset u₁ ∩ I₀ := fun hI => ht2I (Finset.mem_inter.mp hI).2
  have hle := Finset.card_le_card hsub3
  rw [Finset.card_insert_of_notMem hu2_n1, Finset.card_insert_of_notMem ht1_n2,
    Finset.card_insert_of_notMem ht2_nI, G.card_neighborFinset_eq_degree] at hle
  have := hdeg7 u₁
  omega

/-- **Lemma D11 (`PROOF_1D_D7.md` §4):** `|U| = 2`, `Δ = 7`, `H[C₀] ≅ K₄ · K₄` contradiction. -/
theorem u2_k4dotk4_contra_d7 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hdeg7 : ∀ v : V, G.degree v ≤ 7) (hC6 : IsC6Free G)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    (hExt : IsExtR3Free (edgeInducedGraph G S hS.1))
    {U C₀ : Finset V} (hU : U.card = 2) (hdisj : Disjoint U C₀) (hC₀ : C₀.card = 7)
    (hS_lb : 26 ≤ S.card)
    (hdel_eq : (delGraph (edgeInducedGraph G S hS.1) U).edgeFinset.card =
      ((edgeInducedGraph G S hS.1).induce (C₀ : Set V)).edgeFinset.card)
    (hk4 : IsK4DotK4 ((edgeInducedGraph G S hS.1).induce (C₀ : Set V))) : False := by
  obtain ⟨x, T₁, T₂, hxC, hxT1, hxT2, hT1_sub, hT2_sub, hT1_card, hT2_card, hdisj12, hC0_eq,
    hxadj1, hxadj2, hk1, hk2, hC0_edges⟩ :=
    k4dotk4_extract_data_d7 G (edgeInducedGraph G S hS.1) (edgeInducedGraph_le G S hS.1) hC6 hC₀ hk4
  obtain ⟨u₁, u₂, hu12, hU_eq, hd1_eq7, hd2_eq7, hno_u12⟩ :=
    k4dotk4_deg7_h_split G hdeg7 hS hU hS_lb hC0_edges hdel_eq
  have hu1U : u₁ ∈ U := hU_eq ▸ Finset.mem_insert_self _ _
  have hu2U : u₂ ∈ U := hU_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hI0_ge5 := k4dotk4_nbhd_i0_ge5 (edgeInducedGraph G S hS.1) hExt hdisj hU_eq hno_u12
    hd1_eq7 hd2_eq7 hxC hxT1 hxT2 hT1_sub hT2_sub hT1_card hT2_card hC0_eq hxadj1 hxadj2 hk1 hk2
  obtain ⟨t₁, t₂, ht1_T, ht2_T, hG12, hGt1, hGt2⟩ :=
    k4dotk4_ld10_witnesses G hC6 hS hdisj hu12 hu1U hu2U hT1_sub hT2_sub hT1_card hT2_card hk1 hk2 hI0_ge5
  have h5_GI0 := k4dotk4_gi0_ge5 G (edgeInducedGraph G S hS.1) (edgeInducedGraph_le G S hS.1) (hI0_ge5 u₁ hu1U)
  exact k4dotk4_deg_gt7_contra G hdeg7
    (fun h => Finset.disjoint_left.mp hdisj hu2U (hT1_sub (by rw [h]; exact ht1_T)))
    (fun h => Finset.disjoint_left.mp hdisj hu2U (hT2_sub (by rw [h]; exact ht2_T)))
    (fun h => Finset.disjoint_left.mp hdisj12 ht1_T (by rw [h]; exact ht2_T))
    (fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 hu2U)
    (fun h => (Finset.mem_sdiff.mp h).2 (hT1_sub ht1_T))
    (fun h => (Finset.mem_sdiff.mp h).2 (hT2_sub ht2_T))
    hG12 hGt1 hGt2 h5_GI0

/-- **Theorem D11 (`|U| = 2`, `PROOF_1D_D7.md` §4):** Full refutation of `|U| = 2` for `7 ≤ Δ`. -/
theorem case_U_eq_2_d7 {V : Type*} [Fintype V] (G : SimpleGraph V) {Δ : ℕ}
    (hΔ : 7 ≤ Δ) (hdeg : ∀ v : V, G.degree v ≤ Δ) (hC6 : IsC6Free G)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U : Finset V} (hU : U.card = 2)
    (hTB : U.card + compHalfSum (edgeInducedGraph G S hS.1) U ≤ 5) :
    S.card ≤ 5 * Δ - 10 := by
  by_cases hΔ8 : 8 ≤ Δ
  · exact case_U_le_2_d8 hΔ8 hdeg hC6 hS (by omega) hTB
  · have hΔ7 : Δ = 7 := by omega
    subst hΔ7
    by_contra hgt
    have hS_lb : 26 ≤ S.card := by omega
    set H := edgeInducedGraph G S hS.1
    have hExt : IsExtR3Free H := extR3_forbidden_d7 G (by omega) hdeg hC6 hS (by omega)
    have hS_eq : S.card = H.edgeFinset.card :=
      congrArg Finset.card (edgeInducedGraph_edgeFinset G S hS.1).symm
    have hsplit := card_edgeFinset_le_sum_deg_add_del H U
    have hsum_deg : ∑ x ∈ U, H.degree x ≤ 14 := by
      calc ∑ x ∈ U, H.degree x ≤ ∑ _x ∈ U, 7 :=
            Finset.sum_le_sum fun x _ => (edgeInducedGraph_degree_le G S hS.1 x).trans (hdeg x)
        _ = U.card * 7 := Finset.sum_const_nat (fun _ _ => rfl)
        _ = 14 := by rw [hU]
    have h12 : 12 ≤ (delGraph H U).edgeFinset.card := by omega
    obtain ⟨C₀, hdisj, hC₀_7, hdel_eq, hk4⟩ :=
      exists_unique_comp_le7_of_del_ge12 G hdeg hC6 hS hExt U (by change compHalfSum H U ≤ 3; omega) h12
    exact u2_k4dotk4_contra_d7 G hdeg hC6 hS hExt hU hdisj hC₀_7 hS_lb hdel_eq hk4

end LD7
