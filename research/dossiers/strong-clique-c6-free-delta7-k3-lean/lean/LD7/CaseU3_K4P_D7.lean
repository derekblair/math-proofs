/-
  `LD7/CaseU3_K4P_D7.lean`: Barrier 4 (`|U| = 3`, `Δ = 7`) `K₄ + pendant` refutation
  (`PROOF_1D_D7.md` §5 Lemma D14, split cleanly from `CaseU3_K3_D7` so every module stays `≤ 420` LOC).
-/

import LD7.CaseU3_K3_D7

namespace LD7

open scoped Classical
open SimpleGraph CCKP43 LD3 LD8

private lemma c6_of_three_common_K4_d7 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hC6 : IsC6Free G) {U K : Finset V} (hdisj : Disjoint U K) (hK4 : K.card = 4)
    (hK_adj : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y)
    {u u' : V} (hu : u ∈ U) (hu' : u' ∈ U) (hne : u ≠ u')
    (h3 : 3 ≤ ((G.neighborFinset u ∩ K) ∩ (G.neighborFinset u' ∩ K)).card) : False := by
  obtain ⟨T, hT_sub, hT3⟩ := Finset.exists_subset_card_eq h3
  obtain ⟨v₁, v₂, v₃, hv12, hv13, hv23, hT_eq⟩ := Finset.card_eq_three.mp hT3
  have hv1 := Finset.mem_inter.mp (hT_sub (by rw [hT_eq]; simp : v₁ ∈ T))
  have hv2 := Finset.mem_inter.mp (hT_sub (by rw [hT_eq]; simp : v₂ ∈ T))
  have hv3 := Finset.mem_inter.mp (hT_sub (by rw [hT_eq]; simp : v₃ ∈ T))
  have hv1K : v₁ ∈ K := (Finset.mem_inter.mp hv1.1).2
  have hv2K : v₂ ∈ K := (Finset.mem_inter.mp hv2.1).2
  have hv3K : v₃ ∈ K := (Finset.mem_inter.mp hv3.1).2
  have hw_pos : 0 < (((K.erase v₁).erase v₂).erase v₃).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv23.symm, Finset.mem_erase.mpr ⟨hv13.symm, hv3K⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv12.symm, hv2K⟩),
      Finset.card_erase_of_mem hv1K, hK4]
    omega
  obtain ⟨w, hw_er⟩ := Finset.card_pos.mp hw_pos
  rcases Finset.mem_erase.mp hw_er with ⟨hwv3, hw_m2⟩
  rcases Finset.mem_erase.mp hw_m2 with ⟨hwv2, hw_m1⟩
  rcases Finset.mem_erase.mp hw_m1 with ⟨hwv1, hwK⟩
  have hUK : ∀ z ∈ U, ∀ k ∈ K, z ≠ k := fun z hz k hk heq => Finset.disjoint_left.mp hdisj hz (heq ▸ hk)
  exact false_of_six_cycle_ld8 hC6 u v₁ w v₂ u' v₃
    (hUK u hu v₁ hv1K) (hUK u hu w hwK) (hUK u hu v₂ hv2K) hne (hUK u hu v₃ hv3K)
    hwv1.symm hv12 (hUK u' hu' v₁ hv1K).symm hv13
    hwv2 (hUK u' hu' w hwK).symm hwv3 (hUK u' hu' v₂ hv2K).symm hv23 (hUK u' hu' v₃ hv3K)
    ((mem_neighborFinset G u v₁).mp (Finset.mem_inter.mp hv1.1).1)
    (hK_adj v₁ hv1K w hwK hwv1.symm)
    (hK_adj w hwK v₂ hv2K hwv2)
    ((mem_neighborFinset G u' v₂).mp (Finset.mem_inter.mp hv2.2).1).symm
    ((mem_neighborFinset G u' v₃).mp (Finset.mem_inter.mp hv3.2).1)
    ((mem_neighborFinset G u v₃).mp (Finset.mem_inter.mp hv3.1).1).symm

private lemma u3_k4p_K_ge3 {V : Type*} [Fintype V] (G : SimpleGraph V) (hC6 : IsC6Free G)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U C₀ K : Finset V} (hdisj : Disjoint U C₀) (hK4 : K.card = 4) (hK_sub : K ⊆ C₀)
    {p : V} (hC₀_eq : C₀ = insert p K)
    (hK_adjH : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → (edgeInducedGraph G S hS.1).Adj x y)
    {u : V} (huU : u ∈ U)
    (hsum5 : 5 ≤ ((edgeInducedGraph G S hS.1).neighborFinset u ∩ C₀).card +
      ((edgeInducedGraph G S hS.1).neighborFinset u ∩ (Finset.univ \ (U ∪ C₀))).card) :
    3 ≤ (G.neighborFinset u ∩ K).card := by
  let H := edgeInducedGraph G S hS.1
  have hHG := edgeInducedGraph_le G S hS.1
  let I₀ := Finset.univ \ (U ∪ C₀)
  by_contra hlt
  have hle2 : (G.neighborFinset u ∩ K).card ≤ 2 := by omega
  have huC : u ∉ C₀ := Finset.disjoint_left.mp hdisj huU
  have hp4_K : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → HasP4In G C₀ x y := fun x hx y hy hxy => by
    have her : ((K.erase x).erase y).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩), Finset.card_erase_of_mem hx, hK4]
    obtain ⟨w₁, hw1, w₂, hw2, hw12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((K.erase x).erase y).card)
    rcases Finset.mem_erase.mp hw1 with ⟨hw1y, hw1'⟩; rcases Finset.mem_erase.mp hw1' with ⟨hw1x, hw1K⟩
    rcases Finset.mem_erase.mp hw2 with ⟨hw2y, hw2'⟩; rcases Finset.mem_erase.mp hw2' with ⟨hw2x, hw2K⟩
    exact ⟨hK_sub hx, hK_sub hy, w₁, hK_sub hw1K, w₂, hK_sub hw2K, hw1x.symm, hw2x.symm, hxy, hw12, hw1y, hw2y,
      hHG (hK_adjH x hx w₁ hw1K hw1x.symm), hHG (hK_adjH w₁ hw1K w₂ hw2K hw12), hHG (hK_adjH w₂ hw2K y hy hw2y)⟩
  have hS_adj : ∀ {x : V}, x ∉ C₀ → ∀ {v₁ v₂ : V}, v₁ ∈ K → v₂ ∈ K → v₁ ≠ v₂ → H.Adj u x →
      G.Adj u v₁ ∨ G.Adj u v₂ ∨ G.Adj x v₁ ∨ G.Adj x v₂ := fun {x} hxC {v₁ v₂} hv1K hv2K hv12 hux_H => by
    have hex_S : s(u, x) ∈ S := (edgeInducedGraph_edgeFinset G S hS.1) ▸ H.mem_edgeFinset.mpr (H.mem_edgeSet.mpr hux_H)
    have hv12_S : s(v₁, v₂) ∈ S := (edgeInducedGraph_edgeFinset G S hS.1) ▸
      H.mem_edgeFinset.mpr (H.mem_edgeSet.mpr (hK_adjH _ hv1K _ hv2K hv12))
    obtain ⟨q₁, q₂, hq1, hq2, hq⟩ := hS.2 s(u, x) hex_S s(v₁, v₂) hv12_S
    have hq1' : q₁ = u ∨ q₁ = x := by simpa only [Sym2.mem_iff] using hq1
    have hq2' : q₂ = v₁ ∨ q₂ = v₂ := by simpa only [Sym2.mem_iff] using hq2
    rcases hq with heq | hadj
    · have hqC : q₁ ∈ C₀ := by rw [heq]; rcases hq2' with rfl | rfl <;> exact hK_sub ‹_›
      rcases hq1' with rfl | rfl <;> contradiction
    · rcases hq1' with h1 | h1 <;> rcases hq2' with h2 | h2
      · exact Or.inl (h1 ▸ h2 ▸ hadj)
      · exact Or.inr (Or.inl (h1 ▸ h2 ▸ hadj))
      · exact Or.inr (Or.inr (Or.inl (h1 ▸ h2 ▸ hadj)))
      · exact Or.inr (Or.inr (Or.inr (h1 ▸ h2 ▸ hadj)))
  by_cases hex_y : ∃ y ∈ K, G.Adj u y
  · obtain ⟨y, hyK, huy⟩ := hex_y
    have hdiff2 : 2 ≤ (K \ (G.neighborFinset u ∩ K)).card := by
      have h1 := Finset.card_sdiff_add_card_eq_card Finset.inter_subset_right (s := G.neighborFinset u ∩ K) (t := K)
      omega
    obtain ⟨v₁, hv1, v₂, hv2, hv12⟩ := Finset.one_lt_card.mp (by omega : 1 < (K \ (G.neighborFinset u ∩ K)).card)
    have hv1K : v₁ ∈ K := (Finset.mem_sdiff.mp hv1).1; have hv2K : v₂ ∈ K := (Finset.mem_sdiff.mp hv2).1
    have hnu1 : ¬ G.Adj u v₁ := fun h => (Finset.mem_sdiff.mp hv1).2 (Finset.mem_inter.mpr ⟨(mem_neighborFinset G u v₁).mpr h, hv1K⟩)
    have hnu2 : ¬ G.Adj u v₂ := fun h => (Finset.mem_sdiff.mp hv2).2 (Finset.mem_inter.mpr ⟨(mem_neighborFinset G u v₂).mpr h, hv2K⟩)
    have hHC_le3 : (H.neighborFinset u ∩ C₀).card ≤ 3 := by
      have hsub : H.neighborFinset u ∩ C₀ ⊆ insert p (G.neighborFinset u ∩ K) := fun z hz => by
        have hz' := Finset.mem_inter.mp hz
        rcases Finset.mem_insert.mp (hC₀_eq ▸ hz'.2) with hzp | hzK
        · rw [hzp]; exact Finset.mem_insert_self p _
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨(mem_neighborFinset G u z).mpr (hHG ((mem_neighborFinset H u z).mp hz'.1)), hzK⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le p _ |>.trans (by omega))
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by dsimp only [H, I₀] at *; omega : 0 < (H.neighborFinset u ∩ I₀).card)
    have hx_m := Finset.mem_inter.mp hx
    have hxC : x ∉ C₀ := fun h => (Finset.mem_sdiff.mp hx_m.2).2 (Finset.mem_union_right U h)
    have hux : u ≠ x := fun h => (Finset.mem_sdiff.mp hx_m.2).2 (Finset.mem_union_left C₀ (h ▸ huU))
    have hux_H : H.Adj u x := (mem_neighborFinset H u x).mp hx_m.1
    rcases hS_adj hxC hv1K hv2K hv12 hux_H with h | h | h | h
    · exact hnu1 h
    · exact hnu2 h
    · exact hasP4In_no_ext_edge hC6 huC hxC hux (hp4_K y hyK v₁ hv1K fun he => hnu1 (he ▸ huy)) (hHG hux_H) huy h
    · exact hasP4In_no_ext_edge hC6 huC hxC hux (hp4_K y hyK v₂ hv2K fun he => hnu2 (he ▸ huy)) (hHG hux_H) huy h
  · push Not at hex_y
    have hHC_le1 : (H.neighborFinset u ∩ C₀).card ≤ 1 := by
      have hsub : H.neighborFinset u ∩ C₀ ⊆ {p} := fun z hz => by
        have hz' := Finset.mem_inter.mp hz
        rcases Finset.mem_insert.mp (hC₀_eq ▸ hz'.2) with hzp | hzK
        · rw [hzp]; exact Finset.mem_singleton_self p
        · exact absurd (hHG ((mem_neighborFinset H u z).mp hz'.1)) (hex_y z hzK)
      exact (Finset.card_le_card hsub).trans (by simp)
    obtain ⟨x₁, hx1, x₂, hx2, hx12⟩ := Finset.one_lt_card.mp (by dsimp only [H, I₀] at *; omega : 1 < (H.neighborFinset u ∩ I₀).card)
    have hx_ge3 : ∀ x ∈ H.neighborFinset u ∩ I₀, 3 ≤ (G.neighborFinset x ∩ K).card := fun x hx => by
      by_contra hlt_x
      have hdiff2 : 2 ≤ (K \ (G.neighborFinset x ∩ K)).card := by
        have h1 := Finset.card_sdiff_add_card_eq_card Finset.inter_subset_right (s := G.neighborFinset x ∩ K) (t := K)
        omega
      obtain ⟨v₁, hv1, v₂, hv2, hv12⟩ := Finset.one_lt_card.mp (by omega : 1 < (K \ (G.neighborFinset x ∩ K)).card)
      have hv1K : v₁ ∈ K := (Finset.mem_sdiff.mp hv1).1; have hv2K : v₂ ∈ K := (Finset.mem_sdiff.mp hv2).1
      have hx_m := Finset.mem_inter.mp hx
      have hxC : x ∉ C₀ := fun h => (Finset.mem_sdiff.mp hx_m.2).2 (Finset.mem_union_right U h)
      rcases hS_adj hxC hv1K hv2K hv12 ((mem_neighborFinset H u x).mp hx_m.1) with h | h | h | h
      · exact hex_y v₁ hv1K h
      · exact hex_y v₂ hv2K h
      · exact (Finset.mem_sdiff.mp hv1).2 (Finset.mem_inter.mpr ⟨(mem_neighborFinset G x v₁).mpr h, hv1K⟩)
      · exact (Finset.mem_sdiff.mp hv2).2 (Finset.mem_inter.mpr ⟨(mem_neighborFinset G x v₂).mpr h, hv2K⟩)
    have h13 := hx_ge3 x₁ hx1; have h23 := hx_ge3 x₂ hx2
    have hunion_le : ((G.neighborFinset x₁ ∩ K) ∪ (G.neighborFinset x₂ ∩ K)).card ≤ 4 := by
      rw [← hK4]; exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
    have hinter_ge2 : 2 ≤ ((G.neighborFinset x₁ ∩ K) ∩ (G.neighborFinset x₂ ∩ K)).card := by
      have := Finset.card_union_add_card_inter (G.neighborFinset x₁ ∩ K) (G.neighborFinset x₂ ∩ K); omega
    obtain ⟨v₁, hv1, v₂, hv2, hv12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((G.neighborFinset x₁ ∩ K) ∩ (G.neighborFinset x₂ ∩ K)).card)
    have hv1' := Finset.mem_inter.mp hv1; have hv2' := Finset.mem_inter.mp hv2
    have hv1K : v₁ ∈ K := (Finset.mem_inter.mp hv1'.1).2; have hv2K : v₂ ∈ K := (Finset.mem_inter.mp hv2'.1).2
    have hw_pos : 0 < ((K.erase v₁).erase v₂).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv12.symm, hv2K⟩), Finset.card_erase_of_mem hv1K, hK4]; omega
    obtain ⟨w, hw_er⟩ := Finset.card_pos.mp hw_pos
    rcases Finset.mem_erase.mp hw_er with ⟨hwv2, hw_m1⟩; rcases Finset.mem_erase.mp hw_m1 with ⟨hwv1, hwK⟩
    have hx_ui : ∀ x ∈ H.neighborFinset u ∩ I₀, ∀ z ∈ K, x ≠ z := fun x hx z hz heq =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).2 (Finset.mem_union_right U (hK_sub (heq ▸ hz)))
    have hux1 : u ≠ x₁ := fun h => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx1).2).2 (Finset.mem_union_left C₀ (h ▸ huU))
    have hux2 : u ≠ x₂ := fun h => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).2 (Finset.mem_union_left C₀ (h ▸ huU))
    have hUK : ∀ z ∈ K, u ≠ z := fun z hz heq => huC (hK_sub (heq ▸ hz))
    exact false_of_six_cycle_ld8 hC6 u x₁ v₁ w v₂ x₂
      hux1 (hUK v₁ hv1K) (hUK w hwK) (hUK v₂ hv2K) hux2
      (hx_ui x₁ hx1 v₁ hv1K) (hx_ui x₁ hx1 w hwK) (hx_ui x₁ hx1 v₂ hv2K) hx12
      hwv1.symm hv12 (hx_ui x₂ hx2 v₁ hv1K).symm hwv2 (hx_ui x₂ hx2 w hwK).symm (hx_ui x₂ hx2 v₂ hv2K).symm
      (hHG ((mem_neighborFinset H u x₁).mp (Finset.mem_inter.mp hx1).1))
      ((mem_neighborFinset G x₁ v₁).mp (Finset.mem_inter.mp hv1'.1).1)
      (hHG (hK_adjH v₁ hv1K w hwK hwv1.symm)) (hHG (hK_adjH w hwK v₂ hv2K hwv2))
      ((mem_neighborFinset G x₂ v₂).mp (Finset.mem_inter.mp hv2'.2).1).symm
      (hHG ((mem_neighborFinset H u x₂).mp (Finset.mem_inter.mp hx2).1)).symm

private lemma u3_k4p_K_triple_contra {V : Type*} [Fintype V] (G : SimpleGraph V) (hC6 : IsC6Free G)
    {U C₀ K : Finset V} (hU : U.card = 3) (hdisj : Disjoint U C₀) (hK4 : K.card = 4) (hK_sub : K ⊆ C₀)
    (hK_adjG : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y)
    (hK_ge3 : ∀ u ∈ U, 3 ≤ (G.neighborFinset u ∩ K).card) : False := by
  obtain ⟨u₁, u₂, u₃, hu12, hu13, hu23, hU_eq⟩ := Finset.card_eq_three.mp hU
  have hu1U : u₁ ∈ U := by rw [hU_eq]; simp
  have hu2U : u₂ ∈ U := by rw [hU_eq]; simp
  have hu3U : u₃ ∈ U := by rw [hU_eq]; simp
  have hdisj_UK : Disjoint U K := Disjoint.mono_right hK_sub hdisj
  let A₁ := G.neighborFinset u₁ ∩ K
  let A₂ := G.neighborFinset u₂ ∩ K
  let A₃ := G.neighborFinset u₃ ∩ K
  by_cases h12 : 3 ≤ (A₁ ∩ A₂).card
  · exact c6_of_three_common_K4_d7 hC6 hdisj_UK hK4 hK_adjG hu1U hu2U hu12 h12
  · by_cases h13 : 3 ≤ (A₁ ∩ A₃).card
    · exact c6_of_three_common_K4_d7 hC6 hdisj_UK hK4 hK_adjG hu1U hu3U hu13 h13
    · by_cases h23 : 3 ≤ (A₂ ∩ A₃).card
      · exact c6_of_three_common_K4_d7 hC6 hdisj_UK hK4 hK_adjG hu2U hu3U hu23 h23
      · have hex_m : ∀ u ∈ U, ∃ m ∈ K, ∀ z ∈ K, z ≠ m → z ∈ G.neighborFinset u ∩ K := fun u hu => by
          have h3 := hK_ge3 u hu
          have hm1 : (K \ (G.neighborFinset u ∩ K)).card ≤ 1 := by
            have h := Finset.card_sdiff_add_card_eq_card Finset.inter_subset_right (s := G.neighborFinset u ∩ K) (t := K)
            omega
          have hne0 : (K \ (G.neighborFinset u ∩ K)).card ≠ 0 := fun h0 => by
            have heqK : G.neighborFinset u ∩ K = K :=
              Finset.Subset.antisymm Finset.inter_subset_right
                (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0))
            have hu' : u = u₁ ∨ u = u₂ ∨ u = u₃ := by simpa [hU_eq] using hu
            rcases hu' with hu1 | hu2 | hu3
            · rw [hu1] at heqK
              have hsub2 : A₂ ⊆ A₁ ∩ A₂ := Finset.subset_inter
                (fun z hz => by dsimp only [A₁]; rw [heqK]; exact Finset.inter_subset_right hz) Finset.Subset.rfl
              exact h12 (hK_ge3 u₂ hu2U |>.trans (Finset.card_le_card hsub2))
            · rw [hu2] at heqK
              have hsub1 : A₁ ⊆ A₁ ∩ A₂ := Finset.subset_inter Finset.Subset.rfl
                (fun z hz => by dsimp only [A₂]; rw [heqK]; exact Finset.inter_subset_right hz)
              exact h12 (hK_ge3 u₁ hu1U |>.trans (Finset.card_le_card hsub1))
            · rw [hu3] at heqK
              have hsub1 : A₁ ⊆ A₁ ∩ A₃ := Finset.subset_inter Finset.Subset.rfl
                (fun z hz => by dsimp only [A₃]; rw [heqK]; exact Finset.inter_subset_right hz)
              exact h13 (hK_ge3 u₁ hu1U |>.trans (Finset.card_le_card hsub1))
          have h1 : (K \ (G.neighborFinset u ∩ K)).card = 1 := by omega
          obtain ⟨m, hm_sing⟩ := Finset.card_eq_one.mp h1
          have hm_mem : m ∈ K \ (G.neighborFinset u ∩ K) := hm_sing ▸ Finset.mem_singleton_self m
          refine ⟨m, (Finset.mem_sdiff.mp hm_mem).1, fun z hz hzm => ?_⟩
          by_contra hnz
          have hzm_in : z ∈ K \ (G.neighborFinset u ∩ K) := Finset.mem_sdiff.mpr ⟨hz, hnz⟩
          rw [hm_sing, Finset.mem_singleton] at hzm_in
          exact hzm hzm_in
        obtain ⟨m₁, hm1K, hm1_all⟩ := hex_m u₁ hu1U
        obtain ⟨m₂, hm2K, hm2_all⟩ := hex_m u₂ hu2U
        obtain ⟨m₃, hm3K, hm3_all⟩ := hex_m u₃ hu3U
        have hm_inj : ∀ {u u' : V}, ∀ m ∈ K, ∀ m' ∈ K,
            (∀ z ∈ K, z ≠ m → z ∈ G.neighborFinset u ∩ K) →
            (∀ z ∈ K, z ≠ m' → z ∈ G.neighborFinset u' ∩ K) →
            ¬ 3 ≤ ((G.neighborFinset u ∩ K) ∩ (G.neighborFinset u' ∩ K)).card →
            m ≠ m' := fun {u u'} m hmK m' _ hm_all hm'_all hle2 heq => by
          subst heq
          have hsub : K.erase m ⊆ (G.neighborFinset u ∩ K) ∩ (G.neighborFinset u' ∩ K) := fun z hz => by
            rcases Finset.mem_erase.mp hz with ⟨hzm, hzK⟩
            exact Finset.mem_inter.mpr ⟨hm_all z hzK hzm, hm'_all z hzK hzm⟩
          have hcard := Finset.card_erase_of_mem hmK
          have hle := Finset.card_le_card hsub
          omega
        have hm12 := hm_inj m₁ hm1K m₂ hm2K hm1_all hm2_all h12
        have hm13 := hm_inj m₁ hm1K m₃ hm3K hm1_all hm3_all h13
        have hm23 := hm_inj m₂ hm2K m₃ hm3K hm2_all hm3_all h23
        have hUK : ∀ u ∈ U, ∀ m ∈ K, u ≠ m := fun u hu m hm heq =>
          Finset.disjoint_left.mp hdisj_UK hu (heq ▸ hm)
        exact false_of_six_cycle_ld8 hC6 u₁ m₃ u₂ m₁ u₃ m₂
          (hUK u₁ hu1U m₃ hm3K) hu12 (hUK u₁ hu1U m₁ hm1K) hu13 (hUK u₁ hu1U m₂ hm2K)
          (hUK u₂ hu2U m₃ hm3K).symm hm13.symm (hUK u₃ hu3U m₃ hm3K).symm hm23.symm
          (hUK u₂ hu2U m₁ hm1K) hu23 (hUK u₂ hu2U m₂ hm2K)
          (hUK u₃ hu3U m₁ hm1K).symm hm12 (hUK u₃ hu3U m₂ hm2K)
          ((mem_neighborFinset G u₁ m₃).mp (Finset.mem_inter.mp (hm1_all m₃ hm3K hm13.symm)).1)
          ((mem_neighborFinset G u₂ m₃).mp (Finset.mem_inter.mp (hm2_all m₃ hm3K hm23.symm)).1).symm
          ((mem_neighborFinset G u₂ m₁).mp (Finset.mem_inter.mp (hm2_all m₁ hm1K hm12)).1)
          ((mem_neighborFinset G u₃ m₁).mp (Finset.mem_inter.mp (hm3_all m₁ hm1K hm13)).1).symm
          ((mem_neighborFinset G u₃ m₂).mp (Finset.mem_inter.mp (hm3_all m₂ hm2K hm23)).1)
          ((mem_neighborFinset G u₁ m₂).mp (Finset.mem_inter.mp (hm1_all m₂ hm2K hm12.symm)).1).symm

/-- **Lemma D14 (`K₄ + pendant`, `PROOF_1D_D7.md` §5):** rules out `IsK4Pendant` for `|U| = 3`, `Δ = 7`. -/
theorem u3_k4_pendant_d7 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hdeg7 : ∀ v : V, G.degree v ≤ 7) (hC6 : IsC6Free G)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U C₀ : Finset V} (hU : U.card = 3) (hdisj : Disjoint U C₀) (hC₀ : C₀.card = 5)
    (hS_lb : 26 ≤ S.card)
    (hdel_eq : (delGraph (edgeInducedGraph G S hS.1) U).edgeFinset.card =
      ((edgeInducedGraph G S hS.1).induce (C₀ : Set V)).edgeFinset.card)
    (hk4 : IsK4Pendant (edgeInducedGraph G S hS.1) C₀) : False := by
  let H := edgeInducedGraph G S hS.1
  have hHG := edgeInducedGraph_le G S hS.1
  rcases hk4 with ⟨hcard7, a, haC, b, hbC, c, hcC, d, hdC, p, hpC,
    hab, hac, had, hap, hbc, hbd, hbp, hcd, hcp, hdp, eab, eac, ead, ebc, ebd, ecd, _⟩
  let K : Finset V := {a, b, c, d}
  have hK4 : K.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
  have hK_sub : K ⊆ C₀ := fun z hz => by
    simp only [K, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h | h | h <;> rw [h] <;> assumption
  have hC₀_eq : C₀ = insert p K := by
    refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hpC, hK_sub⟩) ?_).symm
    have hpK : p ∉ K := fun h => by
      simp only [K, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h | h <;> [exact hap h.symm; exact hbp h.symm; exact hcp h.symm; exact hdp h.symm]
    rw [Finset.card_insert_of_notMem hpK, hK4, hC₀]
  have hK_adjH : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → H.Adj x y := fun x hx y hy hxy => by
    simp only [K, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with h1 | h1 | h1 | h1 <;> rcases hy with h2 | h2 | h2 | h2
    all_goals try exact absurd (h1.trans h2.symm) hxy
    all_goals rw [h1, h2]
    all_goals first
      | exact eab | exact eac | exact ead | exact eab.symm | exact ebc | exact ebd
      | exact eac.symm | exact ebc.symm | exact ecd | exact ead.symm | exact ebd.symm | exact ecd.symm
  have hsum5 : ∀ u ∈ U, 5 ≤ (H.neighborFinset u ∩ C₀).card +
      (H.neighborFinset u ∩ (Finset.univ \ (U ∪ C₀))).card := fun u huU => by
    have hS_eq : S.card = H.edgeFinset.card := congrArg Finset.card (edgeInducedGraph_edgeFinset G S hS.1).symm
    have hsplit := card_edgeFinset_add_induce_eq H U
    have hsum_er : ∑ x ∈ U, H.degree x = H.degree u + ∑ x ∈ U.erase u, H.degree x :=
      (Finset.add_sum_erase U (fun x => H.degree x) huU).symm
    have her_le : ∑ x ∈ U.erase u, H.degree x ≤ 14 := by
      calc ∑ x ∈ U.erase u, H.degree x ≤ ∑ _x ∈ U.erase u, 7 :=
            Finset.sum_le_sum fun x _ => (edgeInducedGraph_degree_le G S hS.1 x).trans (hdeg7 x)
        _ = (U.erase u).card * 7 := Finset.sum_const_nat (fun _ _ => rfl)
        _ = 14 := by rw [Finset.card_erase_of_mem huU, hU]
    change (delGraph H U).edgeFinset.card = (H.induce (C₀ : Set V)).edgeFinset.card at hdel_eq
    change (H.induce (C₀ : Set V)).edgeFinset.card = 7 at hcard7
    have hdeg5 : 5 + (H.induce (U : Set V)).edgeFinset.card ≤ H.degree u := by omega
    have hsub : H.neighborFinset u ⊆
        (H.neighborFinset u ∩ U) ∪ (H.neighborFinset u ∩ C₀) ∪ (H.neighborFinset u ∩ (Finset.univ \ (U ∪ C₀))) :=
      fun w hw => by
        by_cases hwU : w ∈ U
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hwU⟩))
        · by_cases hwC : w ∈ C₀
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, hwC⟩))
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
              ⟨hw, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => (Finset.mem_union.mp h).elim hwU hwC⟩⟩)
    have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hU_le := degIn_U_le_induce_edges_d7 H U huU
    rw [H.card_neighborFinset_eq_degree] at hc
    omega
  have hK_ge3 : ∀ u ∈ U, 3 ≤ (G.neighborFinset u ∩ K).card := fun u huU =>
    u3_k4p_K_ge3 G hC6 hS hdisj hK4 hK_sub hC₀_eq hK_adjH huU (hsum5 u huU)
  exact u3_k4p_K_triple_contra G hC6 hU hdisj hK4 hK_sub (fun x hx y hy hxy => hHG (hK_adjH x hx y hy hxy)) hK_ge3

end LD7