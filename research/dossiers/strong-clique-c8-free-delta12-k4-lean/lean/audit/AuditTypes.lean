module

public import K4D12.Sanity_D12

#check @K4D12.c8free_strongClique_le_d12
#check @K4D12.c8free_strongClique_le_maxDegree_d12
#check @K4D12.c8free_strongClique_le_fin_d12
#check @K4D12.boundary_k4_d12
#check @K4D12.hairyKDelta_attains_d12

/-- Statement fidelity: the headline restated in plain Mathlib (k = 4, Δ ≥ 12, bound 7(Δ − 3)),
closed by the theorem. -/
example {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (hΔ : 12 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 V)) (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C, ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 7 * (Δ - 3) :=
  K4D12.c8free_strongClique_le_d12 G hΔ hmax hC8 C hC_sub hC_dist

/-- Sharpness at Δ = 12: the hairy K₇ has exactly 63 = 7 · (12 − 3) edges and maximum degree 12. -/
example : (KGLow.hairyKDelta 4 12).edgeFinset.card = 7 * (12 - 3) ∧ (KGLow.hairyKDelta 4 12).maxDegree = 12 :=
  ⟨K4D12.boundary_k4_d12.1, K4D12.boundary_k4_d12.2.1⟩
