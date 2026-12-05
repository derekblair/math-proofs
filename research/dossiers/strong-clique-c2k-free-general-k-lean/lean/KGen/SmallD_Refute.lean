module

public import KGen.SmallD_Bounds
public import KGen.SmallD_T0Bounds
public import KGen.SmallD_PermLift

/-!
  #24 `KGen.SmallD_Refute`: Final refutation for the small-deficiency regime (`2 * T ≤ k - 2`),
  handling the remaining `T = 0` dense-complement case via `SmallD_Forest` + `SmallD_PermLift`,
  and proving both `smallD_extremal_structure` and `smallD_refute`.
-/

namespace KGen

open SimpleGraph

@[expose] public section

private lemma comap_edgeFinset_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (e : Fin S.card ≃ S) :
    (G.comap (fun i => (e i).1)).edgeFinset.card ≤ (inducedEdges G S).card := by
  let f : Fin S.card → V := fun i => (e i).1
  have hf_inj : Function.Injective f := Subtype.val_injective.comp e.injective
  let H : SimpleGraph (Fin S.card) := G.comap f
  have hsub : H.edgeFinset.image (Sym2.map f) ⊆ inducedEdges G S := by
    intro x hx
    obtain ⟨eH, heH, rfl⟩ := Finset.mem_image.mp hx
    rcases eH with ⟨a, b⟩
    refine Finset.mem_filter.mpr
      ⟨(G.mem_edgeFinset).mpr ((H.mem_edgeFinset).mp heH), fun v hv => ?_⟩
    simp only [Sym2.map_mk, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl <;> exact (e _).2
  have hinj : Set.InjOn (Sym2.map f) H.edgeFinset := by
    rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hxy
    rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at hxy
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hf_inj h1, hf_inj h2]
    · rw [hf_inj h1, hf_inj h2]; exact Quot.sound (Sym2.Rel.swap _ _)
  rw [← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card hsub

/-- Refutes the `T = 0, U.card = 2k - 1, k + 1 ≤ U'.card ≤ 2k - 2` dense-induced case. -/
theorem smallD_dense_T0_refute {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset (Sym2 V)) {k Δ : ℕ}
    (hk : 3 ≤ k) (hΔ : 5 * k - 2 ≤ Δ)
    (hC2k : IsC2kFree G k) (hC : CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V)
    (hT0 : compHalfSum (edgeInducedGraph G C hC.1) U = 0)
    (hUcard : U.card = 2 * k - 1)
    (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    (hslack : (2 * k - 1) * (Δ - k + 1) ≤ C.card + (Δ - (5 * k - 2)))
    (hk1 : k + 1 ≤ (U.filter (fun x => 2 * k - 1 ≤ (extNbrs C U x).card)).card)
    (hu'ub : (U.filter (fun x => 2 * k - 1 ≤ (extNbrs C U x).card)).card ≤ 2 * k - 2)
    (hdense : ((U.filter (fun x => 2 * k - 1 ≤ (extNbrs C U x).card)).card - k) *
        ((U.filter (fun x => 2 * k - 1 ≤ (extNbrs C U x).card)).card - 1) + 1 ≤
        (inducedEdges G (U.filter (fun x => 2 * k - 1 ≤ (extNbrs C U x).card))).card) :
    False := by
  let U' := U.filter (fun x => 2 * k - 1 ≤ (extNbrs C U x).card)
  let R := U \ U'
  have hU'_sub : U' ⊆ U := Finset.filter_subset _ U
  have hU_split : R.card + U'.card = U.card := by
    simpa [R, Finset.inter_eq_right.mpr hU'_sub] using Finset.card_sdiff_add_card_inter U U'
  have hacc := card_edgeFinset_le_of_filter_decomp G C hC.1 U U' hU'_sub Δ
    (fun x hx => hdeg x (hU'_sub hx))
  have hacc' : C.card + (inducedEdges G U').card ≤
      U'.card * Δ + R.card * (2 * k - 2) + R.card * (R.card - 1) / 2 := by
    have h1 := hacc.trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left (sum_extNbrs_R_le C U k) _) _) _)
    change C.card + (inducedEdges G U').card ≤
      U'.card * Δ + R.card * (2 * k - 2) + R.card * (R.card - 1) / 2 +
      compHalfSum (edgeInducedGraph G C hC.1) U *
        (2 * compHalfSum (edgeInducedGraph G C hC.1) U + 1) at h1
    rw [hT0] at h1
    simpa only [Nat.zero_mul, Nat.add_zero] using h1
  classical
  obtain ⟨e0⟩ := Fintype.truncEquivFin U'
  have hcard_fin : Fintype.card U' = U'.card := Fintype.card_coe U'
  let e : Fin U'.card ≃ U' := (Fin.castOrderIso hcard_fin.symm).toEquiv.trans e0.symm
  let f : Fin U'.card → V := fun i => (e i).1
  let H : SimpleGraph (Fin U'.card) := G.comap f
  let F : SimpleGraph (Fin U'.card) := Hᶜ
  have hH_card := comap_edgeFinset_le G U' e
  have hcompl_edges : 2 * H.edgeFinset.card + 2 * F.edgeFinset.card = U'.card * (U'.card - 1) := by
    have hsum_deg : ∀ a : Fin U'.card, H.degree a + F.degree a = U'.card - 1 := fun a => by
      have hdisj : Disjoint (H.neighborFinset a) (F.neighborFinset a) := by
        rw [Finset.disjoint_left]; intro b hb1 hb2
        exact ((F.mem_neighborFinset a b).mp hb2).2 ((H.mem_neighborFinset a b).mp hb1)
      have hunion : H.neighborFinset a ∪ F.neighborFinset a = Finset.univ.erase a := by
        ext b
        simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, Finset.mem_erase,
          Finset.mem_univ, and_true, F, SimpleGraph.compl_adj]
        by_cases hadj : H.Adj a b
        · exact ⟨fun _ => (H.ne_of_adj hadj).symm, fun _ => Or.inl hadj⟩
        · simp [hadj, ne_comm]
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
        ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_fin]
    calc 2 * H.edgeFinset.card + 2 * F.edgeFinset.card
        = ∑ a : Fin U'.card, H.degree a + ∑ a : Fin U'.card, F.degree a := by
          rw [SimpleGraph.sum_degrees_eq_twice_card_edges H,
            SimpleGraph.sum_degrees_eq_twice_card_edges F]
      _ = ∑ a : Fin U'.card, (H.degree a + F.degree a) := Finset.sum_add_distrib.symm
      _ = ∑ _a : Fin U'.card, (U'.card - 1) := Finset.sum_congr rfl fun a _ => hsum_deg a
      _ = U'.card * (U'.card - 1) := by simp
  have hcompl_le : U'.card * (U'.card - 1) ≤ 2 * (inducedEdges G U').card + 2 * F.edgeFinset.card := by
    rw [← hcompl_edges]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hH_card) _
  have hur_eq : U'.card + R.card = 2 * k - 1 := by rw [← hUcard, Nat.add_comm, hU_split]
  obtain ⟨hr_kt, hF_card⟩ := nat_T0_bounds k Δ U'.card R.card C.card (inducedEdges G U').card
    F.edgeFinset.card hk hΔ hk1 hu'ub hur_eq hacc' hslack hdense hcompl_le
  have hR_pos : 1 ≤ R.card := by
    change U'.card ≤ 2 * k - 2 at hu'ub
    omega
  have hU'_le_k : Fintype.card (Fin U'.card) ≤ 2 * k - 2 := by
    rw [Fintype.card_fin]
    change U'.card ≤ 2 * k - 2 at hu'ub
    omega
  obtain ⟨paths, hprop, hnd, hsum, _⟩ :=
    exists_pathList_of_edgeCard F R.card k hR_pos hr_kt hU'_le_k hF_card
  have hU'_3 : 3 ≤ U'.card := by
    change k + 1 ≤ U'.card at hk1
    omega
  obtain ⟨π₀, hcnt⟩ := perm_of_pathList (n := U'.card) hU'_3 F paths hprop hnd R.card hsum
  have hwt : 2 * k ≤ hamWt (by omega) (edgeWeight G f) π₀ := by
    have hpt : ∀ i : Fin U'.card,
        1 + (if F.Adj (π₀ i) (π₀ (succMod U'.card (by omega) i)) then 1 else 0) ≤
          edgeWeight G f (π₀ i) (π₀ (succMod U'.card (by omega) i)) := fun i => by
      dsimp [edgeWeight]
      split_ifs with hFadj hGadj <;> [exact False.elim (hFadj.2 hGadj); omega; omega; omega]
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpt i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.mul_one]
      at hsum_le
    change U'.card + _ ≤ hamWt (by omega) (edgeWeight G f) π₀ at hsum_le
    omega
  exact absurd_of_hamWt_ge G hk hC2k hC hU'_sub (fun x hx => (Finset.mem_filter.mp hx).2)
    (by omega) e π₀ hwt

/-- Structural characterization of extremal/near-extremal `SmallD` strong cliques:
    if `(2 * k - 1) * (Δ - k + 1) ≤ C.card + (Δ - (5 * k - 2))` and `2 * T ≤ k - 2`,
    then `T = 0`, `U.card = 2k - 1`, `G[U]` is complete, all `x ∈ U` have `≥ 2k - 1` external
    clique neighbors, and `C.card ≤ (2 * k - 1) * (Δ - k + 1)`. -/
theorem smallD_extremal_structure {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset (Sym2 V)) {k Δ : ℕ}
    (hk : 3 ≤ k) (hΔ : 5 * k - 2 ≤ Δ)
    (hC2k : IsC2kFree G k) (hC : CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V)
    (hUT : U.card + compHalfSum (edgeInducedGraph G C hC.1) U ≤ 2 * k - 1)
    (hsmallT : 2 * compHalfSum (edgeInducedGraph G C hC.1) U ≤ k - 2)
    (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    (hslack : (2 * k - 1) * (Δ - k + 1) ≤ C.card + (Δ - (5 * k - 2))) :
    compHalfSum (edgeInducedGraph G C hC.1) U = 0 ∧
    U.card = 2 * k - 1 ∧
    (∀ x ∈ U, ∀ y ∈ U, x ≠ y → G.Adj x y) ∧
    (∀ x ∈ U, 2 * k - 1 ≤ (extNbrs C U x).card) ∧
    C.card ≤ (2 * k - 1) * (Δ - k + 1) := by
  let U' := U.filter (fun x => 2 * k - 1 ≤ (extNbrs C U x).card)
  let T := compHalfSum (edgeInducedGraph G C hC.1) U
  have hU'_sub : U' ⊆ U := Finset.filter_subset _ U
  have hU'_ge : k + 1 ≤ U'.card :=
    smallD_U'_ge_k_succ_one G C hC.1 U hk hΔ hUT hsmallT hdeg hslack
  have hU'_ub : U'.card ≤ 2 * k - 1 := (Finset.card_le_card hU'_sub).trans (by omega)
  have hU'_eq : U'.card = 2 * k - 1 := by
    by_contra hne
    have hlt : U'.card ≤ 2 * k - 2 := by omega
    by_cases hsparse : (inducedEdges G U').card ≤ (U'.card - k) * (U'.card - 1)
    · exact absurd_of_sparse_induced G hk hC2k hC hU'_sub
        (fun x hx => (Finset.mem_filter.mp hx).2) hU'_ge hsparse
    · have hdense : (U'.card - k) * (U'.card - 1) + 1 ≤ (inducedEdges G U').card := by omega
      by_cases hcase : 1 ≤ T ∨ U.card < 2 * k - 1
      · exact smallD_dense_T_pos_or_short_U G C hC.1 U hk hΔ hUT hsmallT hdeg hslack
          hU'_ge hlt hdense hcase
      · push Not at hcase
        exact smallD_dense_T0_refute G C hk hΔ hC2k hC U (by omega) (by omega) hdeg hslack
          hU'_ge hlt hdense
  have hT0 : T = 0 := by have := Finset.card_le_card hU'_sub; dsimp [T]; omega
  have hUc : U.card = 2 * k - 1 := by have := Finset.card_le_card hU'_sub; omega
  have hUeq : U' = U := Finset.eq_of_subset_of_card_le hU'_sub (by omega)
  have hdeg_ext : ∀ x ∈ U, 2 * k - 1 ≤ (extNbrs C U x).card := fun x hx =>
    (Finset.mem_filter.mp (show x ∈ U' from hUeq.symm ▸ hx)).2
  have hclique : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → G.Adj x y := fun x hx y hy hne => by
    by_contra hnadj
    exact absurd_of_U'_eq_two_k_sub_one G hk hC2k hC hU'_sub
      (fun z hz => (Finset.mem_filter.mp hz).2) hU'_eq
      (show x ∈ U' from hUeq.symm ▸ hx) (show y ∈ U' from hUeq.symm ▸ hy) hne hnadj
  have hind_ge : (2 * k - 1) * (k - 1) ≤ (inducedEdges G U).card := by
    classical
    obtain ⟨e0⟩ := Fintype.truncEquivFin U
    have hcard_fin : Fintype.card U = U.card := Fintype.card_coe U
    let e : Fin U.card ≃ U := (Fin.castOrderIso hcard_fin.symm).toEquiv.trans e0.symm
    let f : Fin U.card → V := fun i => (e i).1
    have hf_inj : Function.Injective f := Subtype.val_injective.comp e.injective
    let H : SimpleGraph (Fin U.card) := G.comap f
    have hH_card := comap_edgeFinset_le G U e
    have hH_deg : ∀ a : Fin U.card, H.degree a = U.card - 1 := fun a => by
      have hne_univ : H.neighborFinset a = Finset.univ.erase a := by
        ext b
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true, H,
          SimpleGraph.comap_adj]
        constructor
        · intro hadj hab; subst hab; exact G.loopless.irrefl _ hadj
        · intro hba; exact hclique (f a) (e a).2 (f b) (e b).2 (fun h => hba.symm (hf_inj h))
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hne_univ,
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
    change H.edgeFinset.card ≤ (inducedEdges G U).card at hH_card
    have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges H
    have htot : ∑ a : Fin U.card, H.degree a = 2 * ((2 * k - 1) * (k - 1)) := by
      rw [Finset.sum_congr rfl fun a _ => hH_deg a, Finset.sum_const, Finset.card_fin,
        smul_eq_mul, hUc]
      have heven : 2 * k - 2 = 2 * (k - 1) := by omega
      rw [show (2 * k - 1) - 1 = 2 * k - 2 by omega, heven,
        Nat.mul_left_comm (2 * k - 1) 2 (k - 1)]
    omega
  have hacc := card_edgeFinset_le_of_decomp G C hC.1 U Δ hdeg
  have hC_le : C.card ≤ (2 * k - 1) * (Δ - k + 1) := by
    have heq : (2 * k - 1) * (Δ - k + 1) + (2 * k - 1) * (k - 1) = (2 * k - 1) * Δ := by
      rw [← Nat.mul_add]; congr 1; omega
    have hT0' : compHalfSum (edgeInducedGraph G C hC.1) U = 0 := hT0
    rw [hT0', hUc] at hacc
    omega
  exact ⟨hT0, hUc, hclique, hdeg_ext, hC_le⟩

/-- Small-deficiency upper bound (`2 * T ≤ k - 2`) for Theorem A1. -/
theorem smallD_refute {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset (Sym2 V)) {k Δ : ℕ}
    (hk : 3 ≤ k) (hΔ : 5 * k - 2 ≤ Δ)
    (hC2k : IsC2kFree G k) (hC : CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V)
    (hUT : U.card + compHalfSum (edgeInducedGraph G C hC.1) U ≤ 2 * k - 1)
    (hsmallT : 2 * compHalfSum (edgeInducedGraph G C hC.1) U ≤ k - 2)
    (hdeg : ∀ x ∈ U, G.degree x ≤ Δ) :
    C.card ≤ (2 * k - 1) * (Δ - k + 1) := by
  by_cases hslack : (2 * k - 1) * (Δ - k + 1) ≤ C.card + (Δ - (5 * k - 2))
  · exact (smallD_extremal_structure G C hk hΔ hC2k hC U hUT hsmallT hdeg hslack).2.2.2.2
  · omega

end

end KGen
