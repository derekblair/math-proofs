module

public import KGLow.Main_Parametric
public import KGLow.Woodall_Thm4
public import KGLow.K4_KST_N15

/-!
  #16 `KGLow.Main`: **UNCONDITIONAL Theorem R1** (`threshR1 k ≤ Δ`, `k ≥ 3`), discharging
  `WoodallThm4Prop k` via `KGLow.woodall_thm4_c2kfree` (`E1`-clean, zero `open scoped Classical`,
  re-exports `KGLow.threshR1` and `KGLow.c8free_strongClique_le_d14`).
-/

namespace KGLow

open SimpleGraph

@[expose] public section

private lemma woodallThm4Prop_holds {k : ℕ} (hk : 3 ≤ k) : WoodallThm4Prop k :=
  fun n F _ hn hC2k => by
    have h0 := woodall_thm4_c2kfree hk F (by rw [Fintype.card_fin]; exact hn) hC2k
    rwa [Fintype.card_fin] at h0

/-- **Theorem R1 (`k ≥ 3`, `threshR1 k ≤ Δ`, Unconditional Pure Mathlib):**
    In any finite `C_{2k}`-free simple graph `G` with `G.maxDegree ≤ Δ` and `threshR1 k ≤ Δ`,
    every strong clique `C` of `E(G)` (pairwise `G.lineGraph.edist ≤ 2`) satisfies
    `C.card ≤ (2 * k - 1) * (Δ - k + 1)`. -/
theorem c2kfree_strongClique_le
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : threshR1 k ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ (2 * k - 1) * (Δ - k + 1) :=
  c2kfree_strongClique_le_of_woodall G hk hΔ (woodallThm4Prop_holds hk) hmax hC2k C hC_sub hC_dist

/-- **Corollary R1a (Exact `4 * k - 2` Threshold for ALL `3 ≤ k ≤ 9`, Unconditional):** -/
theorem c2kfree_strongClique_le_4k_sub_2
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hk9 : k ≤ 9) (hΔ : 4 * k - 2 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ (2 * k - 1) * (Δ - k + 1) :=
  c2kfree_strongClique_le_4k_sub_2_of_woodall G hk hk9 hΔ (woodallThm4Prop_holds hk)
    hmax hC2k C hC_sub hC_dist

/-- **Corollary (`max (4 * k - 2) (22 * k / 5 - 4)` Form, Unconditional):** -/
theorem c2kfree_strongClique_le_max_form
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : max (4 * k - 2) (22 * k / 5 - 4) ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ (2 * k - 1) * (Δ - k + 1) :=
  c2kfree_strongClique_le_max_of_woodall G hk hΔ (woodallThm4Prop_holds hk) hmax hC2k C hC_sub hC_dist

/-- **Corollary (`Δ = G.maxDegree`, `threshR1 k ≤ G.maxDegree`):** -/
theorem c2kfree_strongClique_le_maxDegree
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 3 ≤ k) (hΔ : threshR1 k ≤ G.maxDegree)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ (2 * k - 1) * (G.maxDegree - k + 1) :=
  c2kfree_strongClique_le_maxDegree_of_woodall G hk hΔ (woodallThm4Prop_holds hk)
    hC2k C hC_sub hC_dist

/-- **Fin Specialization (`V = Fin N`):** -/
theorem c2kfree_strongClique_le_fin
    {N k Δ : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hk : 3 ≤ k) (hΔ : threshR1 k ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : Fin N) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 (Fin N)))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ (2 * k - 1) * (Δ - k + 1) :=
  c2kfree_strongClique_le_fin_of_woodall G hk hΔ (woodallThm4Prop_holds hk) hmax hC2k C hC_sub hC_dist

end
end KGLow
