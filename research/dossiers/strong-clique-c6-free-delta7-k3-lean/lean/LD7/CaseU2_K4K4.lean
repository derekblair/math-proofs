/-
  `LD7/CaseU2_K4K4.lean`: Barrier 3 (`|U| = 2`, `Δ = 7`) structural characterization
  of `{C₆, ExtR3}`-free 7-vertex 12-edge graphs (`IsK4DotK4`) (`PROOF_1D_D7.md` §4 Lemma D10).
  Does NOT import `LD10.CaseU4_K3` (`PLAN_1D.md` module DAG).
-/

import LD7.CaseU2_Helpers_D7

namespace LD7

open scoped Classical
open SimpleGraph CCKP43 LD3 LD8

/-- `IsK4DotK4 F`: `F` consists of two `K₄` cliques sharing a single vertex `x` (`T₁ ∪ T₂ ∪ {x}`). -/
def IsK4DotK4 {W : Type*} (F : SimpleGraph W) : Prop :=
  ∃ (x : W) (T₁ T₂ : Finset W),
    x ∉ T₁ ∧ x ∉ T₂ ∧ Disjoint T₁ T₂ ∧
    T₁.card = 3 ∧ T₂.card = 3 ∧
    (∀ u ∈ T₁, F.Adj x u) ∧ (∀ u ∈ T₂, F.Adj x u) ∧
    (∀ u ∈ T₁, ∀ v ∈ T₁, u ≠ v → F.Adj u v) ∧
    (∀ u ∈ T₂, ∀ v ∈ T₂, u ≠ v → F.Adj u v) ∧
    (∀ w : W, w = x ∨ w ∈ T₁ ∨ w ∈ T₂)

/-- **Lemma D10 (`PROOF_1D_D7.md` §4):** Any `{C₆, ExtR3}`-free graph on `n ≤ 7` vertices with
    `12 ≤ |E(F)|` satisfies `n = 7` and `F ≅ K₄ · K₄`. -/
theorem c6free_extR3_le7_ge12_is_K4dotK4 {W : Type*} [Fintype W] (F : SimpleGraph W)
    (hC6 : IsC6Free F) (hExt : IsExtR3Free F) (hcard : Fintype.card W ≤ 7)
    (h12 : 12 ≤ F.edgeFinset.card) :
    Fintype.card W = 7 ∧ IsK4DotK4 F := by
  have hle6_lt12 : ∀ h : Fintype.card W ≤ 6, False := fun h6 => by
    by_cases h5 : Fintype.card W ≤ 5
    · have hk2 := F.card_edgeFinset_le_card_choose_two
      have hch := Nat.choose_le_choose 2 h5
      have hv : Nat.choose 5 2 = 10 := by decide
      have h10 : F.edgeFinset.card ≤ 10 := hk2.trans (hch.trans (le_of_eq hv))
      omega
    · have hw6 : Fintype.card W = 6 := by omega
      have hne : (Finset.univ : Finset W).Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
      obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image Finset.univ (fun w => F.degree w) hne
      have hdeg_le : ∀ w : W, F.degree w ≤ F.degree v := fun w => hv_max w (Finset.mem_univ w)
      have hdv5 : F.degree v ≤ 5 := by
        have := F.degree_lt_card_verts v; omega
      have hhand : 2 * F.edgeFinset.card ≤ 6 * F.degree v := by
        calc 2 * F.edgeFinset.card = ∑ w : W, F.degree w := (SimpleGraph.sum_degrees_eq_twice_card_edges F).symm
          _ ≤ ∑ _w : W, F.degree v := Finset.sum_le_sum fun w _ => hdeg_le w
          _ = 6 * F.degree v := by rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, hw6, Nat.mul_comm]
      set N := F.neighborFinset v
      set R := (Finset.univ.erase v) \ N
      have hN_card : N.card = F.degree v := F.card_neighborFinset_eq_degree v
      have hNR_card : N.card + R.card + 1 = 6 := by
        have hN_sub : N ⊆ Finset.univ.erase v := fun w hw =>
          Finset.mem_erase.mpr ⟨(F.ne_of_adj ((F.mem_neighborFinset v w).mp hw)).symm, Finset.mem_univ _⟩
        have h1 := Finset.card_sdiff_add_card_eq_card hN_sub
        have h2 := Finset.card_erase_of_mem (Finset.mem_univ v)
        rw [Finset.card_univ, hw6] at h2
        change R.card + N.card = (Finset.univ.erase v).card at h1; omega
      have hdecomp := card_edgeFinset_decomp_at_vertex F v
      change F.edgeFinset.card = F.degree v + (F.induce (N : Set W)).edgeFinset.card +
        (∑ u ∈ R, (F.neighborFinset u ∩ N).card) + (F.induce (R : Set W)).edgeFinset.card at hdecomp
      rcases (by omega : F.degree v ≤ 3 ∨ F.degree v = 4 ∨ F.degree v = 5) with hd3 | hd4 | hd5
      · omega
      · have hNN3 := extR3_four_set_edges_le_three hExt v (Finset.Subset.rfl : F.neighborFinset v ⊆ F.neighborFinset v)
          (by change N.card = 4; omega)
        change (F.induce (N : Set W)).edgeFinset.card ≤ 3 at hNN3
        obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp (by omega : R.card = 1)
        have hr0_N : (F.neighborFinset r₀ ∩ N).card ≤ 4 :=
          (Finset.card_le_card Finset.inter_subset_right).trans (by omega)
        have hsum_r0 : ∑ u ∈ R, (F.neighborFinset u ∩ N).card = (F.neighborFinset r₀ ∩ N).card := by
          rw [hr₀, Finset.sum_singleton]
        have hRR0 : (F.induce (R : Set W)).edgeFinset.card = 0 := by
          have hk := (F.induce (R : Set W)).card_edgeFinset_le_card_choose_two
          have hcoe : Fintype.card (R : Set W) = R.card := Fintype.card_coe R
          rw [hcoe, show R.card = 1 by omega] at hk
          have hc : Nat.choose 1 2 = 0 := by decide
          omega
        omega
      · have hR0 : R.card = 0 := by omega
        have hsum0 : ∑ u ∈ R, (F.neighborFinset u ∩ N).card = 0 := by
          rw [Finset.card_eq_zero.mp hR0, Finset.sum_empty]
        have hRR0 : (F.induce (R : Set W)).edgeFinset.card = 0 := by
          have hk := (F.induce (R : Set W)).card_edgeFinset_le_card_choose_two
          have hcoe : Fintype.card (R : Set W) = R.card := Fintype.card_coe R
          rw [hcoe, hR0] at hk
          have hc : Nat.choose 0 2 = 0 := by decide
          omega
        have hNN4 := extR3_nbhd_edges_le_of_not_dvd3 hC6 hExt v (by
          change N.card % 3 ≠ 0; rw [hN_card, hd5]; decide)
        change (F.induce (N : Set W)).edgeFinset.card + 1 ≤ N.card at hNN4
        omega
  have hw7 : Fintype.card W = 7 := by
    by_contra hne7; exact hle6_lt12 (by omega)
  refine ⟨hw7, ?_⟩
  have hne : (Finset.univ : Finset W).Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image Finset.univ (fun w => F.degree w) hne
  have hdeg_le : ∀ w : W, F.degree w ≤ F.degree v := fun w => hv_max w (Finset.mem_univ w)
  have hdv6 : F.degree v ≤ 6 := by
    have := F.degree_lt_card_verts v; omega
  have hhand : 2 * F.edgeFinset.card ≤ 7 * F.degree v := by
    calc 2 * F.edgeFinset.card = ∑ w : W, F.degree w := (SimpleGraph.sum_degrees_eq_twice_card_edges F).symm
      _ ≤ ∑ _w : W, F.degree v := Finset.sum_le_sum fun w _ => hdeg_le w
      _ = 7 * F.degree v := by rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, hw7, Nat.mul_comm]
  set N := F.neighborFinset v
  set R := (Finset.univ.erase v) \ N
  have hN_card : N.card = F.degree v := F.card_neighborFinset_eq_degree v
  have hNR_card : N.card + R.card + 1 = 7 := by
    have hN_sub : N ⊆ Finset.univ.erase v := fun w hw =>
      Finset.mem_erase.mpr ⟨(F.ne_of_adj ((F.mem_neighborFinset v w).mp hw)).symm, Finset.mem_univ _⟩
    have h1 := Finset.card_sdiff_add_card_eq_card hN_sub
    have h2 := Finset.card_erase_of_mem (Finset.mem_univ v)
    rw [Finset.card_univ, hw7] at h2
    change R.card + N.card = (Finset.univ.erase v).card at h1; omega
  have hdecomp := card_edgeFinset_decomp_at_vertex F v
  change F.edgeFinset.card = F.degree v + (F.induce (N : Set W)).edgeFinset.card +
    (∑ u ∈ R, (F.neighborFinset u ∩ N).card) + (F.induce (R : Set W)).edgeFinset.card at hdecomp
  have hR_disj : ∀ r ∈ R, r ∉ insert v N := fun r hr h => by
    have hr' := Finset.mem_sdiff.mp hr
    rcases Finset.mem_insert.mp h with rfl | hN
    · exact Finset.notMem_erase r Finset.univ hr'.1
    · exact hr'.2 hN
  rcases (by omega : F.degree v ≤ 3 ∨ F.degree v = 4 ∨ F.degree v = 5 ∨ F.degree v = 6) with
    hd3 | hd4 | hd5 | hd6
  · omega
  · exfalso
    have hNN3 := extR3_four_set_edges_le_three hExt v (Finset.Subset.rfl : F.neighborFinset v ⊆ F.neighborFinset v)
      (by change N.card = 4; omega)
    change (F.induce (N : Set W)).edgeFinset.card ≤ 3 at hNN3
    obtain ⟨r₁, r₂, hr12, hReq⟩ := Finset.card_eq_two.mp (by omega : R.card = 2)
    have hr1R : r₁ ∈ R := hReq ▸ Finset.mem_insert_self r₁ {r₂}
    have hr2R : r₂ ∈ R := hReq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂)
    have hRR1 : (F.induce (R : Set W)).edgeFinset.card ≤ 1 := by
      have hk := (F.induce (R : Set W)).card_edgeFinset_le_card_choose_two
      have hcoe : Fintype.card (R : Set W) = R.card := Fintype.card_coe R
      rw [hcoe, show R.card = 2 by omega] at hk
      have hc : Nat.choose 2 2 = 1 := by decide
      omega
    have hsum_r : ∑ u ∈ R, (F.neighborFinset u ∩ N).card =
        (F.neighborFinset r₁ ∩ N).card + (F.neighborFinset r₂ ∩ N).card := by
      rw [hReq, Finset.sum_pair hr12]
    have h1_le4 : (F.neighborFinset r₁ ∩ N).card ≤ 4 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by omega)
    have h2_le4 : (F.neighborFinset r₂ ∩ N).card ≤ 4 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by omega)
    have hle2_A : ∀ {r a : W}, r ∈ R → a ∈ R → r ≠ a →
        (F.neighborFinset a ∩ N).card ≤ 4 →
        3 ≤ (F.neighborFinset r ∩ N).card → False := fun {r a} hr ha hra ha4 h3 => by
      have hr4 : (F.neighborFinset r ∩ N).card ≤ 4 :=
        (Finset.card_le_card Finset.inter_subset_right).trans (by omega)
      have hNN1 : (F.induce (N : Set W)).edgeFinset.card ≤ 1 := by
        have h := extR3_indep_compl_edges_le hExt v r (by change r ∉ insert v N; exact hR_disj r hr)
          (by change 3 ≤ (F.neighborFinset r ∩ N).card; exact h3)
        change (F.induce (N : Set W)).edgeFinset.card ≤ (N \ (F.neighborFinset r ∩ N)).card.choose 2 +
          (N \ (F.neighborFinset r ∩ N)).card at h
        have hs := Finset.card_sdiff_of_subset (Finset.inter_subset_right : F.neighborFinset r ∩ N ⊆ N)
        have h_card_diff : (N \ (F.neighborFinset r ∩ N)).card ≤ 1 := by omega
        have hch := Nat.choose_le_choose 2 h_card_diff
        have hv : Nat.choose 1 2 = 0 := by decide
        omega
      by_cases ha2 : 2 ≤ (F.neighborFinset a ∩ N).card
      · have hdisj := c6free_nr_disjoint_of_ge3_ge2 hC6 v (by change r ∉ insert v N; exact hR_disj r hr)
          (by change a ∉ insert v N; exact hR_disj a ha) hra
          (by change 3 ≤ (F.neighborFinset r ∩ N).card; exact h3)
          (by change 2 ≤ (F.neighborFinset a ∩ N).card; exact ha2)
        change Disjoint (F.neighborFinset r ∩ N) (F.neighborFinset a ∩ N) at hdisj
        have hu := Finset.card_le_card (Finset.union_subset
          (Finset.inter_subset_right : F.neighborFinset r ∩ N ⊆ N)
          (Finset.inter_subset_right : F.neighborFinset a ∩ N ⊆ N))
        rw [Finset.card_union_of_disjoint hdisj] at hu
        omega
      · have htot : (F.neighborFinset r ∩ N).card + (F.neighborFinset a ∩ N).card ≤ 5 := by omega
        have htot_eq : (F.neighborFinset r₁ ∩ N).card + (F.neighborFinset r₂ ∩ N).card =
            (F.neighborFinset r ∩ N).card + (F.neighborFinset a ∩ N).card := by
          rcases Finset.mem_insert.mp (hReq ▸ ha) with ha_r1 | h2
          · rcases Finset.mem_insert.mp (hReq ▸ hr) with h1 | h1
            · exact absurd (h1.trans ha_r1.symm) hra
            · rw [ha_r1, Finset.mem_singleton.mp h1, add_comm]
          · rw [Finset.mem_singleton.mp h2]
            rcases Finset.mem_insert.mp (hReq ▸ hr) with hr_r1 | h1
            · rw [hr_r1]
            · exact absurd (Finset.mem_singleton.mp h1 |>.trans (Finset.mem_singleton.mp h2).symm) hra
        omega
    have h1_le2 : (F.neighborFinset r₁ ∩ N).card ≤ 2 := by
      by_contra hgt2; exact hle2_A hr1R hr2R hr12 h2_le4 (by omega)
    have h2_le2 : (F.neighborFinset r₂ ∩ N).card ≤ 2 := by
      by_contra hgt2; exact hle2_A hr2R hr1R hr12.symm h1_le4 (by omega)
    have hA1_eq2 : (F.neighborFinset r₁ ∩ N).card = 2 := by omega
    have hA2_eq2 : (F.neighborFinset r₂ ∩ N).card = 2 := by omega
    have hE3_eq : (F.induce (N : Set W)).edgeFinset.card = 3 := by omega
    have hR1_eq : (F.induce (R : Set W)).edgeFinset.card = 1 := by omega
    have hadj12 : F.Adj r₁ r₂ := by
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (F.induce (R : Set W)).edgeFinset.card)
      induction e using Sym2.ind with | _ x y =>
        have hxy : F.Adj x.1 y.1 := by
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he; exact he
        have hxR : x.1 = r₁ ∨ x.1 = r₂ := by simpa [hReq] using x.2
        have hyR : y.1 = r₁ ∨ y.1 = r₂ := by simpa [hReq] using y.2
        rcases hxR with hx1 | hx2 <;> rcases hyR with hy1 | hy2
        · exact absurd (hx1.trans hy1.symm) (F.ne_of_adj hxy)
        · exact hx1 ▸ hy2 ▸ hxy
        · exact hx2 ▸ hy1 ▸ hxy.symm
        · exact absurd (hx2.trans hy2.symm) (F.ne_of_adj hxy)
    exact four_vert_edges3_classify hC6 hExt v rfl (by rw [hN_card, hd4]) hE3_eq
      (fun w => by have := hdeg_le w; omega)
      (hR_disj r₁ hr1R) (hR_disj r₂ hr2R) hr12 hA1_eq2 hA2_eq2 hadj12
  · exfalso
    have hNN4 := extR3_nbhd_edges_le_of_not_dvd3 hC6 hExt v (by
      change N.card % 3 ≠ 0; rw [hN_card, hd5]; decide)
    change (F.induce (N : Set W)).edgeFinset.card + 1 ≤ N.card at hNN4
    obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp (by omega : R.card = 1)
    have hr0R : r₀ ∈ R := hr₀ ▸ Finset.mem_singleton_self r₀
    have hsum_r0 : ∑ u ∈ R, (F.neighborFinset u ∩ N).card = (F.neighborFinset r₀ ∩ N).card := by
      rw [hr₀, Finset.sum_singleton]
    have hRR0 : (F.induce (R : Set W)).edgeFinset.card = 0 := by
      have hk := (F.induce (R : Set W)).card_edgeFinset_le_card_choose_two
      have hcoe : Fintype.card (R : Set W) = R.card := Fintype.card_coe R
      rw [hcoe, show R.card = 1 by omega] at hk
      have hc : Nat.choose 1 2 = 0 := by decide
      omega
    have hr0_N : (F.neighborFinset r₀ ∩ N).card ≤ 5 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by omega)
    by_cases hle2 : (F.neighborFinset r₀ ∩ N).card ≤ 2
    · omega
    · have h_indep := extR3_indep_compl_edges_le hExt v r₀ (by change r₀ ∉ insert v N; exact hR_disj r₀ hr0R)
        (by change 3 ≤ (F.neighborFinset r₀ ∩ N).card; omega)
      change (F.induce (N : Set W)).edgeFinset.card ≤ (N \ (F.neighborFinset r₀ ∩ N)).card.choose 2 +
        (N \ (F.neighborFinset r₀ ∩ N)).card at h_indep
      have hs := Finset.card_sdiff_of_subset (Finset.inter_subset_right : F.neighborFinset r₀ ∩ N ⊆ N)
      have hdiff2 : (N \ (F.neighborFinset r₀ ∩ N)).card ≤ 2 := by omega
      have hch := Nat.choose_le_choose 2 hdiff2
      have hv : Nat.choose 2 2 = 1 := by decide
      omega
  · have hR0 : R.card = 0 := by omega
    have hsum0 : ∑ u ∈ R, (F.neighborFinset u ∩ N).card = 0 := by
      rw [Finset.card_eq_zero.mp hR0, Finset.sum_empty]
    have hRR0 : (F.induce (R : Set W)).edgeFinset.card = 0 := by
      have hk := (F.induce (R : Set W)).card_edgeFinset_le_card_choose_two
      have hcoe : Fintype.card (R : Set W) = R.card := Fintype.card_coe R
      rw [hcoe, hR0] at hk
      have hc : Nat.choose 0 2 = 0 := by decide
      omega
    have h6_nbhd := extR3_nbhd_edges_le_six hC6 hExt v (by
      change N.card = 6; rw [hN_card, hd6])
    change (F.induce (N : Set W)).edgeFinset.card ≤ 5 ∨
      ((F.induce (N : Set W)).edgeFinset.card = 6 ∧
        ∃ T₁ T₂ : Finset W, Disjoint T₁ T₂ ∧ T₁ ∪ T₂ = N ∧
          T₁.card = 3 ∧ T₂.card = 3 ∧
          (∀ x ∈ T₁, ∀ y ∈ T₁, x ≠ y → F.Adj x y) ∧
          (∀ x ∈ T₂, ∀ y ∈ T₂, x ≠ y → F.Adj x y)) at h6_nbhd
    rcases h6_nbhd with hNN5 | ⟨_, T₁, T₂, hdisj12, hU12, hT1, hT2, hK1, hK2⟩
    · omega
    · have hvN : v ∉ N := fun h => F.loopless.irrefl v ((F.mem_neighborFinset v v).mp h)
      have hvT1 : v ∉ T₁ := fun h => hvN (hU12 ▸ Finset.mem_union_left _ h)
      have hvT2 : v ∉ T₂ := fun h => hvN (hU12 ▸ Finset.mem_union_right _ h)
      have hsub1 : T₁ ⊆ N := hU12 ▸ Finset.subset_union_left
      have hsub2 : T₂ ⊆ N := hU12 ▸ Finset.subset_union_right
      have hall_w : ∀ w : W, w = v ∨ w ∈ T₁ ∨ w ∈ T₂ := fun w => by
        have h_univ : insert v N = Finset.univ := Finset.eq_univ_of_card _
          (by rw [Finset.card_insert_of_notMem hvN, hN_card, hd6, hw7])
        have hw' : w ∈ insert v N := h_univ.symm ▸ Finset.mem_univ w
        rcases Finset.mem_insert.mp hw' with rfl | hwN
        · exact Or.inl rfl
        · exact Or.inr (Finset.mem_union.mp (hU12.symm ▸ hwN))
      exact ⟨v, T₁, T₂, hvT1, hvT2, hdisj12, hT1, hT2,
        fun u hu => (F.mem_neighborFinset v u).mp (hsub1 hu),
        fun u hu => (F.mem_neighborFinset v u).mp (hsub2 hu),
        hK1, hK2, hall_w⟩

end LD7
