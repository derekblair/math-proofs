module

public import KGLow.Main
public import KGLow.Stability_Parametric
public import KGLow.StabilityUnique_Iso

/-!
  #18b `KGLow.StabilityUnique`: **UNCONDITIONAL** linear stability & exact `SimpleGraph.Iso`
  extremal uniqueness for Route R1 (`threshR1 k + 1 ≤ Δ`, `3 ≤ k ≤ 9` at `4 * k - 1 ≤ Δ`,
  and zero-Woodall `k = 4, Δ ≥ 15`). Adapted from `KGen.StabilityUnique` (`PORT_DIFF_LOG.md`,
  **E1** / **E5** clean, `[DecidableEq V]` ONLY on `c2kfree_strongClique_stability`).
-/

namespace KGLow

open SimpleGraph

@[expose] public section

private lemma woodallThm4Prop_holds' {k : ℕ} (hk : 3 ≤ k) : WoodallThm4Prop k :=
  fun n F _ hn hC2k => by
    have h0 := woodall_thm4_c2kfree hk F (by rw [Fintype.card_fin]; exact hn) hC2k
    rwa [Fintype.card_fin] at h0

private lemma nat_eq_implies_hbig {k Δ Ccard : ℕ}
    (hk : 3 ≤ k) (hΔ : threshR1 k + 1 ≤ Δ)
    (heq : Ccard = (2 * k - 1) * (Δ - k + 1)) :
    (2 * k - 2) * Δ - (2 * k - 1) * (k - 1) + (threshR1 k + 1) ≤ Ccard := by
  have h4k := four_mul_sub_two_le_threshR1 hk
  have hk_sub_le : (2 * k - 1) * (k - 1) ≤ (2 * k - 2) * Δ := by
    have h1 : 2 * k - 1 ≤ 2 * (2 * k - 2) := by omega
    calc (2 * k - 1) * (k - 1) ≤ (2 * (2 * k - 2)) * (k - 1) := Nat.mul_le_mul_right _ h1
      _ = (2 * k - 2) * (2 * (k - 1)) := by rw [Nat.mul_comm 2 (2 * k - 2), Nat.mul_assoc]
      _ ≤ (2 * k - 2) * Δ := Nat.mul_le_mul_left _ (by omega)
  have hmul1 : (2 * k - 1) * (Δ - k + 1) + (2 * k - 1) * (k - 1) = (2 * k - 1) * Δ := by
    rw [← Nat.mul_add]; congr 1; omega
  have hmul2 : (2 * k - 1) * Δ = (2 * k - 2) * Δ + Δ := by
    rw [show 2 * k - 1 = (2 * k - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
  omega

private lemma card_top_edgeFinset_coe {V : Type*} [Fintype V] [DecidableEq V]
    {U : Finset V} {k : ℕ} (hk : 3 ≤ k) (hUc : U.card = 2 * k - 1) :
    (⊤ : SimpleGraph U).edgeFinset.card = (2 * k - 1) * (k - 1) := by
  have hdeg : ∀ u : U, (⊤ : SimpleGraph U).degree u = 2 * k - 2 := fun u => by
    have hnbr : (⊤ : SimpleGraph U).neighborFinset u = Finset.univ.erase u := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj, Finset.mem_erase,
        Finset.mem_univ, and_true, ne_eq]
      exact ne_comm
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr,
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_coe, hUc]
    omega
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (⊤ : SimpleGraph U)
  have htot : ∑ u : U, (⊤ : SimpleGraph U).degree u = 2 * ((2 * k - 1) * (k - 1)) := by
    rw [Finset.sum_congr rfl fun u _ => hdeg u, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, hUc, smul_eq_mul]
    have heven : 2 * k - 2 = 2 * (k - 1) := by omega
    rw [heven, Nat.mul_left_comm (2 * k - 1) 2 (k - 1)]
  omega

private lemma extremal_forcing_balance
    {k Δ C_in C_out S : ℕ} (hk : 3 ≤ k) (hΔ : 2 * k - 1 ≤ Δ)
    (hsum : C_in + C_out = (2 * k - 1) * (Δ - k + 1))
    (hCin : C_in ≤ (2 * k - 1) * (k - 1))
    (hCout : C_out ≤ S)
    (hS : S ≤ (2 * k - 1) * (Δ - (2 * k - 2))) :
    C_in = (2 * k - 1) * (k - 1) ∧ S = (2 * k - 1) * (Δ - (2 * k - 2)) := by
  have hsplit : (2 * k - 1) * (k - 1) + (2 * k - 1) * (Δ - (2 * k - 2)) =
      (2 * k - 1) * (Δ - k + 1) := by
    rw [← Nat.mul_add]; congr 1; omega
  omega

private lemma extremal_structure_from_stability
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : 2 * k - 1 ≤ Δ)
    (C : Finset (Sym2 V)) (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (heq : C.card = (2 * k - 1) * (Δ - k + 1))
    (hstab : ∃ U : Finset V, U.card = 2 * k - 1 ∧
      (∀ u ∈ U, ∀ v ∈ U, u ≠ v → G.Adj u v) ∧
      (∀ e ∈ C, ∃ u ∈ U, u ∈ e) ∧
      (∀ w : V, w ∉ U → (U.filter fun u => G.Adj u w).card ≤ 1) ∧
      (∀ u ∈ U, (Finset.univ.filter fun w => w ∉ U ∧ s(u, w) ∈ C).card ≤ Δ - (2 * k - 2))) :
    ∃ U : Finset V, U.card = 2 * k - 1 ∧
      (∀ e ∈ C, ∃ u ∈ U, u ∈ e) ∧
      (∀ u ∈ U, ∀ v ∈ U, u ≠ v → s(u, v) ∈ C) ∧
      (∀ u ∈ U, (Finset.univ.filter fun w => w ∉ U ∧ s(u, w) ∈ C).card = Δ + 2 - 2 * k) ∧
      (∀ w ∉ U, ∀ u₁ ∈ U, ∀ u₂ ∈ U, s(u₁, w) ∈ C → s(u₂, w) ∈ C → u₁ = u₂) := by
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
      · rw [Subtype.ext h1, Subtype.ext h2]
        exact Sym2.eq_swap⟩
  have hpart : C_in.card + C_out.card = C.card :=
    Finset.card_filter_add_card_filter_not (s := C) (p := fun e => ∀ v ∈ e, v ∈ U)
  have hCin_sub : C_in ⊆ K_U := fun e he => by
    obtain ⟨heC, hall⟩ := Finset.mem_filter.mp he
    rcases e with ⟨a, b⟩
    have hadj : G.Adj a b := hC_sub _ heC
    have haU : a ∈ U := hall a (Sym2.mem_mk_left a b)
    have hbU : b ∈ U := hall b (Sym2.mem_mk_right a b)
    refine Finset.mem_map.mpr ⟨s(⟨a, haU⟩, ⟨b, hbU⟩), ?_, rfl⟩
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
    exact fun h => G.ne_of_adj hadj (congrArg Subtype.val h)
  have hKU_card : K_U.card = (2 * k - 1) * (k - 1) := by
    rw [Finset.card_map, card_top_edgeFinset_coe hk hUc]
  have hCin_le : C_in.card ≤ (2 * k - 1) * (k - 1) :=
    (Finset.card_le_card hCin_sub).trans hKU_card.le
  have hCout_sub : C_out ⊆ U.biUnion (fun u => (B u).image (fun w => s(u, w))) := by
    intro e he
    obtain ⟨heC, hnot⟩ := Finset.mem_filter.mp he
    obtain ⟨u, huU, hue⟩ := hChit e heC
    rcases e with ⟨a, b⟩
    rcases Sym2.mem_iff.mp hue with hua | hub
    · have hbU : b ∉ U := fun hb => hnot fun v hv => by
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact hua ▸ huU
        · exact hb
      exact Finset.mem_biUnion.mpr ⟨u, huU, Finset.mem_image.mpr
        ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbU, by rw [hua]; exact heC⟩, by rw [hua]⟩⟩
    · have haU : a ∉ U := fun ha => hnot fun v hv => by
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact ha
        · exact hub ▸ huU
      exact Finset.mem_biUnion.mpr ⟨u, huU, Finset.mem_image.mpr
        ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haU, by rw [hub, Sym2.eq_swap]; exact heC⟩,
          by rw [hub, Sym2.eq_swap]⟩⟩
  have hCout_le : C_out.card ≤ ∑ u ∈ U, (B u).card :=
    (Finset.card_le_card hCout_sub).trans
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun u _ => Finset.card_image_le))
  have hSum_le : ∑ u ∈ U, (B u).card ≤ (2 * k - 1) * (Δ - (2 * k - 2)) := by
    calc ∑ u ∈ U, (B u).card ≤ ∑ _u ∈ U, (Δ - (2 * k - 2)) := Finset.sum_le_sum hBdeg
      _ = (2 * k - 1) * (Δ - (2 * k - 2)) := by rw [Finset.sum_const, hUc, smul_eq_mul]
  have hbal := extremal_forcing_balance hk hΔ (hpart.trans heq) hCin_le hCout_le hSum_le
  have hCin_eq : C_in = K_U :=
    Finset.eq_of_subset_of_card_le hCin_sub (by rw [hKU_card, hbal.1])
  have hUedges : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → s(u, v) ∈ C := fun u hu v hv huv => by
    have hmem : s(u, v) ∈ K_U := Finset.mem_map.mpr ⟨s(⟨u, hu⟩, ⟨v, hv⟩), by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
      exact fun h => huv (congrArg Subtype.val h), rfl⟩
    exact (Finset.mem_filter.mp (hCin_eq ▸ hmem)).1
  have hB_eq : ∀ u ∈ U, (B u).card = Δ + 2 - 2 * k := by
    have hsum_eq : ∑ u ∈ U, (B u).card = ∑ _u ∈ U, (Δ - (2 * k - 2)) := by
      rw [Finset.sum_const, hUc, smul_eq_mul, hbal.2]
    have hall := (Finset.sum_eq_sum_iff_of_le hBdeg).mp hsum_eq
    intro u hu; rw [hall u hu]; omega
  have huniq : ∀ w ∉ U, ∀ u₁ ∈ U, ∀ u₂ ∈ U, s(u₁, w) ∈ C → s(u₂, w) ∈ C → u₁ = u₂ :=
    fun w hw u₁ hu₁ u₂ hu₂ h1 h2 =>
      Finset.card_le_one.mp (hWdeg w hw) u₁ (Finset.mem_filter.mpr ⟨hu₁, hC_sub _ h1⟩)
        u₂ (Finset.mem_filter.mpr ⟨hu₂, hC_sub _ h2⟩)
  exact ⟨U, hUc, hChit, hUedges, hB_eq, huniq⟩

/-- **Theorem R1-Stab(1) (Linear-Gap Stability at `threshR1 k + 1 ≤ Δ`, Unconditional):**
    Explicit `[DecidableEq V]` per **E1**. -/
theorem c2kfree_strongClique_stability
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : threshR1 k + 1 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    (hbig : (2 * k - 2) * Δ - (2 * k - 1) * (k - 1) + (threshR1 k + 1) ≤ C.card) :
    ∃ U : Finset V, U.card = 2 * k - 1 ∧
      (∀ u ∈ U, ∀ v ∈ U, u ≠ v → G.Adj u v) ∧
      (∀ e ∈ C, ∃ u ∈ U, u ∈ e) ∧
      (∀ w : V, w ∉ U → (U.filter fun u => G.Adj u w).card ≤ 1) ∧
      (∀ u ∈ U, (Finset.univ.filter fun w => w ∉ U ∧ s(u, w) ∈ C).card ≤ Δ - (2 * k - 2)) :=
  c2kfree_strongClique_stability_of_woodall G hk hΔ (woodallThm4Prop_holds' hk)
    hmax hC2k C hC_sub hC_dist hbig

/-- **Theorem R1-Stab(2) (Exact Extremal Uniqueness at `threshR1 k + 1 ≤ Δ`, Unconditional):**
    Pure Mathlib `SimpleGraph.fromEdgeSet (C : Set (Sym2 V))` per **E5**; zero `[DecidableEq V]`. -/
theorem c2kfree_strongClique_unique_extremal
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : threshR1 k + 1 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    (heq : C.card = (2 * k - 1) * (Δ - k + 1)) :
    Nonempty (((SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).induce {v : V | ∃ w, s(v, w) ∈ C}) ≃g
      hairyKDelta k Δ) := by
  let _ : DecidableEq V := Classical.decEq V
  have h4k := four_mul_sub_two_le_threshR1 hk
  have hstab := c2kfree_strongClique_stability G hk hΔ hmax hC2k C hC_sub hC_dist
    (nat_eq_implies_hbig hk hΔ heq)
  obtain ⟨U, hUc, hChit, hUedges, hBcard, huniq⟩ :=
    extremal_structure_from_stability G hk (by omega) C hC_sub heq hstab
  exact iso_hairyKDelta_of_structure hk (by omega) C U hUc hChit hUedges hBcard huniq

/-- **Exact Extremal Uniqueness (`3 ≤ k ≤ 9`, `4k - 1 ≤ Δ`, Unconditional):** -/
theorem c2kfree_strongClique_unique_4k_sub_1
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hk9 : k ≤ 9) (hΔ : 4 * k - 1 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    (heq : C.card = (2 * k - 1) * (Δ - k + 1)) :
    Nonempty (((SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).induce {v : V | ∃ w, s(v, w) ∈ C}) ≃g
      hairyKDelta k Δ) :=
  c2kfree_strongClique_unique_extremal G hk (by rw [threshR1_eq_4k_sub_2 hk9]; omega)
    hmax hC2k C hC_sub hC_dist heq

/-- **Unconditional `k = 4, Δ ≥ 15` Exact Extremal Uniqueness (ZERO Woodall):** -/
theorem c8free_strongClique_unique_d15
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 15 ≤ Δ)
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
  have hΔ' : threshR1 4 + 1 ≤ Δ := by rw [threshR1_eq_4k_sub_2 (by decide)]; exact hΔ
  have heq' : C.card = (2 * 4 - 1) * (Δ - 4 + 1) := by
    have : 7 * (Δ - 3) = (2 * 4 - 1) * (Δ - 4 + 1) := by congr 1; omega
    exact heq.trans this
  have hbig0 := nat_eq_implies_hbig (k := 4) (Δ := Δ) (by decide) hΔ' heq'
  have hbig : 6 * Δ - 21 + 15 ≤ C.card := by
    rw [threshR1_eq_4k_sub_2 (by decide)] at hbig0; exact hbig0
  have hstab := c8free_strongClique_stability_d15 G hΔ hmax hC8 C hC_sub hC_dist hbig
  obtain ⟨U, hUc, hChit, hUedges, hBcard, huniq⟩ :=
    extremal_structure_from_stability G (k := 4) (by decide) (by omega) C hC_sub heq'
      (by
        obtain ⟨U, h1, h2, h3, h4, h5⟩ := hstab
        exact ⟨U, h1, h2, h3, h4, fun u hu => by have := h5 u hu; omega⟩)
  exact iso_hairyKDelta_of_structure (k := 4) (by decide) (by omega) C U hUc hChit hUedges hBcard huniq

end
end KGLow
