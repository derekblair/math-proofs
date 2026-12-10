module

public import K4D13.Main
public import K4D13.Sanity_HairyK
public import KGLow.StabilityUnique_Iso

/-!
  #10 `K4D13.StabilityUnique_D13`: **Theorem 2** (`c8free_strongClique_stability_d14` for `14 ≤ Δ`,
  `c8free_strongClique_stability_d13_eq` for `Δ = 13` equality) and **Theorem 3**
  (`c8free_strongClique_unique_d13`: exact `≃g KGLow.hairyKDelta 4 Δ` for all `13 ≤ Δ`,
  **E1** / **E5** clean with zero `[DecidableEq V]` on uniqueness).
-/

namespace K4D13

open SimpleGraph KGLow

@[expose] public section

private lemma stability_dispatch_d13
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 13 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    {δ : ℕ} (hmode : (Δ = 13 ∧ δ = 1) ∨ (14 ≤ Δ ∧ δ = Δ - 13))
    (hlow : 7 * (Δ - 3) + 1 ≤ C.card + δ) :
    ∃ U : Finset V, U.card = 7 ∧
      (∀ u ∈ U, ∀ v ∈ U, u ≠ v → G.Adj u v) ∧
      (∀ e ∈ C, ∃ u ∈ U, u ∈ e) ∧
      (∀ w : V, w ∉ U → (U.filter fun u => G.Adj u w).card ≤ 1) ∧
      (∀ u ∈ U, (Finset.univ.filter fun w => w ∉ U ∧ s(u, w) ∈ C).card ≤ Δ - 6) := by
  have hdeg : ∀ x : V, G.degree x ≤ Δ := fun x => (G.degree_le_maxDegree x).trans hmax
  have hC_sc : KGen.CCKP43M.IsStrongCliqueSet G C :=
    ⟨hC_sub, fun e₁ he₁ e₂ he₂ =>
      (KGen.CCKP43M.strongAdj_iff_lineGraph_edist_le_two G
        ⟨e₁, hC_sub e₁ he₁⟩ ⟨e₂, hC_sub e₂ he₂⟩).mpr
        (hC_dist e₁ he₁ e₂ he₂ (hC_sub e₁ he₁) (hC_sub e₂ he₂))⟩
  obtain ⟨U, hUT⟩ := KGen.tutte_berge_exists_strongClique G (by decide : 3 ≤ 4) hC8 C hC_sc
  by_cases hT4 : 4 ≤ KGen.compHalfSum (KGen.edgeInducedGraph G C hC_sub) U
  · exfalso
    have h4 := wall1_T_ge_4_bound_slack G hΔ hC8 C hC_sub U (fun x _ => hdeg x) hUT hT4
    rcases hmode with ⟨rfl, rfl⟩ | ⟨h14, rfl⟩
    · omega
    · have hle := Nat.le_mul_of_pos_left (Δ - 13) (by omega : 0 < KGen.compHalfSum (KGen.edgeInducedGraph G C hC_sub) U)
      omega
  · by_cases hT3 : KGen.compHalfSum (KGen.edgeInducedGraph G C hC_sub) U = 3
    · exact (wall1_T_eq_3_dispatch G hΔ hC8 C hC_sc hdeg U hUT hT3).2 δ hmode hlow
    · obtain ⟨hUc, hT0, hclique⟩ :=
        smallT_extremal_structure_d13 G hΔ hC8 C hC_sc U (fun x _ => hdeg x) hUT (by omega) hmode hlow
      have hhit : ∀ e ∈ C, ∃ u ∈ U, u ∈ e := fun e heC => by
        have havoid := KGen.card_filter_avoid_U_le G C hC_sub U
        have h0 : (C.filter (fun e => ∀ v ∈ e, v ∉ U)).card = 0 := by
          have : KGen.compHalfSum (KGen.edgeInducedGraph G C hC_sub) U = 0 := hT0
          rw [this] at havoid; omega
        have hnot : e ∉ C.filter (fun e => ∀ v ∈ e, v ∉ U) := by
          rw [Finset.card_eq_zero.mp h0]; exact Finset.notMem_empty e
        by_contra hno
        exact hnot (Finset.mem_filter.mpr ⟨heC, fun v hv hvU => hno ⟨v, hvU, hv⟩⟩)
      have hE19 : 19 ≤ (G.induce (U : Set V)).edgeFinset.card := by
        have hsub : (U.offDiag.image (fun p => s(p.1, p.2))) ⊆
            (G.induce (U : Set V)).edgeFinset.image (Sym2.map Subtype.val) := by
          intro e he
          obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
          obtain ⟨haU, hbU, hne⟩ := Finset.mem_offDiag.mp hab
          exact Finset.mem_image.mpr
            ⟨s(⟨a, haU⟩, ⟨b, hbU⟩), ((G.induce (U : Set V)).mem_edgeFinset).mpr (hclique a haU b hbU hne), rfl⟩
        have hcard21 : 21 ≤ (U.offDiag.image (fun p => s(p.1, p.2))).card := by
          have hsubI : KGen.inducedEdges G U ⊆ completeEdges U := by
            intro e he
            obtain ⟨heG, hall⟩ := Finset.mem_filter.mp he
            rw [mem_completeEdges]; refine ⟨?_, hall⟩
            rcases e with ⟨a, b⟩
            simpa [Sym2.mk_isDiag_iff] using G.ne_of_adj (G.mem_edgeFinset.mp heG)
          have hs := Finset.card_sdiff_add_card_eq_card hsubI
          have hid := two_mul_inducedEdges_add_complEdges G U
          unfold complEdges at hid
          rw [hUc] at hid
          change 21 ≤ (completeEdges U).card
          omega
        exact le_trans (by omega) ((Finset.card_le_card hsub).trans Finset.card_image_le)
      have hWdeg : ∀ w : V, w ∉ U → (U.filter fun u => G.Adj u w).card ≤ 1 :=
        fun w hw => dense7_ext_deg_le_one G hC8 hUc hE19 hw
      have hBdeg : ∀ u ∈ U, (Finset.univ.filter fun w => w ∉ U ∧ s(u, w) ∈ C).card ≤ Δ - 6 := by
        intro u hu
        let A := U.erase u
        let B := Finset.univ.filter fun w => w ∉ U ∧ s(u, w) ∈ C
        have hsubA : A ⊆ G.neighborFinset u := fun v hv => by
          obtain ⟨hne, hvU⟩ := Finset.mem_erase.mp hv
          exact (G.mem_neighborFinset u v).mpr (hclique u hu v hvU hne.symm)
        have hsubB : B ⊆ G.neighborFinset u := fun w hw =>
          (G.mem_neighborFinset u w).mpr (hC_sub _ (Finset.mem_filter.mp hw).2.2)
        have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun w hwA hwB =>
          (Finset.mem_filter.mp hwB).2.1 (Finset.mem_erase.mp hwA).2
        have hsum := Finset.card_le_card (Finset.union_subset hsubA hsubB)
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hu, hUc,
          G.card_neighborFinset_eq_degree] at hsum
        have hdu := hdeg u; change B.card ≤ Δ - 6; omega
      exact ⟨U, hUc, hclique, hhit, hWdeg, hBdeg⟩

/-- **Theorem 2(a) (Linear-Gap Stability for `14 ≤ Δ`, Unconditional):**
    Explicit `[DecidableEq V]` per `E1`; `6 * Δ - 7 = 7 * (Δ - 3) - (Δ - 13) + 1`. -/
theorem c8free_strongClique_stability_d14
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 14 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    (hbig : 6 * Δ - 7 ≤ C.card) :
    ∃ U : Finset V, U.card = 7 ∧
      (∀ u ∈ U, ∀ v ∈ U, u ≠ v → G.Adj u v) ∧
      (∀ e ∈ C, ∃ u ∈ U, u ∈ e) ∧
      (∀ w : V, w ∉ U → (U.filter fun u => G.Adj u w).card ≤ 1) ∧
      (∀ u ∈ U, (Finset.univ.filter fun w => w ∉ U ∧ s(u, w) ∈ C).card ≤ Δ - 6) :=
  stability_dispatch_d13 G (by omega) hmax hC8 C hC_sub hC_dist
    (Or.inr ⟨hΔ, rfl⟩) (by omega)

/-- **Theorem 2(b) (Exact-Equality Structural Stability at `Δ = 13`, Unconditional):** -/
theorem c8free_strongClique_stability_d13_eq
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmax : G.maxDegree ≤ 13)
    (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    (heq : C.card = 70) :
    ∃ U : Finset V, U.card = 7 ∧
      (∀ u ∈ U, ∀ v ∈ U, u ≠ v → G.Adj u v) ∧
      (∀ e ∈ C, ∃ u ∈ U, u ∈ e) ∧
      (∀ w : V, w ∉ U → (U.filter fun u => G.Adj u w).card ≤ 1) ∧
      (∀ u ∈ U, (Finset.univ.filter fun w => w ∉ U ∧ s(u, w) ∈ C).card ≤ 7) := by
  have hst := stability_dispatch_d13 G (le_refl 13) hmax hC8 C hC_sub hC_dist
    (Or.inl ⟨rfl, rfl⟩) (by omega)
  simpa using hst

private lemma card_top_edgeFinset_k7 {V : Type*} [Fintype V] [DecidableEq V]
    {U : Finset V} (hUc : U.card = 7) :
    (⊤ : SimpleGraph U).edgeFinset.card = 21 := by
  have hdeg : ∀ u : U, (⊤ : SimpleGraph U).degree u = 6 := fun u => by
    have hnbr : (⊤ : SimpleGraph U).neighborFinset u = Finset.univ.erase u := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj, Finset.mem_erase,
        Finset.mem_univ, and_true, ne_eq]
      exact ne_comm
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr,
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_coe, hUc]
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (⊤ : SimpleGraph U)
  have htot : ∑ u : U, (⊤ : SimpleGraph U).degree u = 42 := by
    rw [Finset.sum_congr rfl fun u _ => hdeg u, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, hUc, smul_eq_mul]
  omega

/-- **Theorem 3 (Exact Extremal Uniqueness for ALL `13 ≤ Δ`, Unconditional Pure Mathlib):**
    Pure Mathlib `SimpleGraph.Iso` (`≃g`), ZERO `[DecidableEq V]` per `E1`/`E5`. -/
theorem c8free_strongClique_unique_d13
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 13 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    (heq : C.card = 7 * (Δ - 3)) :
    Nonempty (((SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).induce {v : V | ∃ w, s(v, w) ∈ C}) ≃g
      hairyKDelta 4 Δ) := by
  let _ : DecidableEq V := Classical.decEq V
  have hstab : ∃ U : Finset V, U.card = 7 ∧
      (∀ u ∈ U, ∀ v ∈ U, u ≠ v → G.Adj u v) ∧
      (∀ e ∈ C, ∃ u ∈ U, u ∈ e) ∧
      (∀ w : V, w ∉ U → (U.filter fun u => G.Adj u w).card ≤ 1) ∧
      (∀ u ∈ U, (Finset.univ.filter fun w => w ∉ U ∧ s(u, w) ∈ C).card ≤ Δ - 6) := by
    by_cases h13 : Δ = 13
    · subst h13
      exact c8free_strongClique_stability_d13_eq G hmax hC8 C hC_sub hC_dist (by omega)
    · exact c8free_strongClique_stability_d14 G (by omega) hmax hC8 C hC_sub hC_dist (by omega)
  obtain ⟨U, hUc, _, hChit, hWdeg, hBdeg⟩ := hstab
  let B : V → Finset V := fun u => Finset.univ.filter fun w => w ∉ U ∧ s(u, w) ∈ C
  let C_in := C.filter fun e => ∀ v ∈ e, v ∈ U
  let C_out := C.filter fun e => ¬ ∀ v ∈ e, v ∈ U
  let K_U := (⊤ : SimpleGraph U).edgeFinset.map
    ⟨Sym2.map Subtype.val, fun x y h => by
      rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
      simp only [Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Subtype.ext h1, Subtype.ext h2]
      · rw [Subtype.ext h1, Subtype.ext h2]; exact Sym2.eq_swap⟩
  have hpart : C_in.card + C_out.card = C.card :=
    Finset.card_filter_add_card_filter_not (s := C) (p := fun e => ∀ v ∈ e, v ∈ U)
  have hCin_sub : C_in ⊆ K_U := fun e he => by
    obtain ⟨heC, hall⟩ := Finset.mem_filter.mp he
    rcases e with ⟨a, b⟩
    have hadj : G.Adj a b := hC_sub _ heC
    refine Finset.mem_map.mpr ⟨s(⟨a, hall a (Sym2.mem_mk_left a b)⟩, ⟨b, hall b (Sym2.mem_mk_right a b)⟩), ?_, rfl⟩
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
    exact fun h => G.ne_of_adj hadj (congrArg Subtype.val h)
  have hKU_card : K_U.card = 21 := by rw [Finset.card_map, card_top_edgeFinset_k7 hUc]
  have hCin_le : C_in.card ≤ 21 := (Finset.card_le_card hCin_sub).trans hKU_card.le
  have hCout_sub : C_out ⊆ U.biUnion (fun u => (B u).image (fun w => s(u, w))) := fun e he => by
    obtain ⟨heC, hnot⟩ := Finset.mem_filter.mp he
    obtain ⟨u, huU, hue⟩ := hChit e heC
    rcases e with ⟨a, b⟩
    rcases Sym2.mem_iff.mp hue with hua | hub
    · have hbU : b ∉ U := fun hb => hnot fun v hv => by
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> [exact hua ▸ huU; exact hb]
      exact Finset.mem_biUnion.mpr ⟨u, huU, Finset.mem_image.mpr
        ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbU, hua ▸ heC⟩, by rw [hua]⟩⟩
    · have haU : a ∉ U := fun ha => hnot fun v hv => by
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> [exact ha; exact hub ▸ huU]
      exact Finset.mem_biUnion.mpr ⟨u, huU, Finset.mem_image.mpr
        ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haU, by rw [hub, Sym2.eq_swap]; exact heC⟩,
          by rw [hub, Sym2.eq_swap]⟩⟩
  have hCout_le : C_out.card ≤ ∑ u ∈ U, (B u).card :=
    (Finset.card_le_card hCout_sub).trans
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun u _ => Finset.card_image_le))
  have hSum_le : ∑ u ∈ U, (B u).card ≤ 7 * (Δ - 6) := by
    calc ∑ u ∈ U, (B u).card ≤ ∑ _u ∈ U, (Δ - 6) := Finset.sum_le_sum hBdeg
      _ = 7 * (Δ - 6) := by rw [Finset.sum_const, hUc, smul_eq_mul]
  have hbal : C_in.card = 21 ∧ ∑ u ∈ U, (B u).card = 7 * (Δ - 6) := by
    have hsplit : 21 + 7 * (Δ - 6) = 7 * (Δ - 3) := by omega
    omega
  have hCin_eq : C_in = K_U := Finset.eq_of_subset_of_card_le hCin_sub (by rw [hKU_card, hbal.1])
  have hUedges : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → s(u, v) ∈ C := fun u hu v hv huv => by
    have hmem : s(u, v) ∈ K_U := Finset.mem_map.mpr ⟨s(⟨u, hu⟩, ⟨v, hv⟩), by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
      exact fun h => huv (congrArg Subtype.val h), rfl⟩
    exact (Finset.mem_filter.mp (hCin_eq ▸ hmem)).1
  have hB_eq : ∀ u ∈ U, (B u).card = Δ + 2 - 2 * 4 := by
    have hsum_eq : ∑ u ∈ U, (B u).card = ∑ _u ∈ U, (Δ - 6) := by
      rw [Finset.sum_const, hUc, smul_eq_mul, hbal.2]
    have hall := (Finset.sum_eq_sum_iff_of_le hBdeg).mp hsum_eq
    intro u hu; rw [hall u hu]; omega
  have huniq : ∀ w ∉ U, ∀ u₁ ∈ U, ∀ u₂ ∈ U, s(u₁, w) ∈ C → s(u₂, w) ∈ C → u₁ = u₂ :=
    fun w hw u₁ hu₁ u₂ hu₂ h1 h2 =>
      Finset.card_le_one.mp (hWdeg w hw) u₁ (Finset.mem_filter.mpr ⟨hu₁, hC_sub _ h1⟩)
        u₂ (Finset.mem_filter.mpr ⟨hu₂, hC_sub _ h2⟩)
  exact iso_hairyKDelta_of_structure (k := 4) (by decide) (by omega) C U hUc hChit hUedges hB_eq huniq

end
end K4D13
