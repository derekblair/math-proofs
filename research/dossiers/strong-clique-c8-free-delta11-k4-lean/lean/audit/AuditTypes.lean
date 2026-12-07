module

public import K4D11.Sanity_D11

#check @K4D11.c8free_strongClique_le_d11
#check @K4D11.c8free_strongClique_le_maxDegree_d11
#check @K4D11.c8free_strongClique_le_fin_d11
#check @K4D11.boundary_k4_d11
#check @K4D11.hairyKDelta_attains_d11

/-- Statement fidelity: the headline restated in plain Mathlib (k = 4, Δ ≥ 11, bound 7(Δ − 3)),
closed by the theorem. -/
example {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (hΔ : 11 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 V)) (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C, ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 7 * (Δ - 3) :=
  K4D11.c8free_strongClique_le_d11 G hΔ hmax hC8 C hC_sub hC_dist

/-- Sharpness at Δ = 11: the hairy K₇ has exactly 56 = 7 · (11 − 3) edges and maximum degree 11. -/
example : (KGLow.hairyKDelta 4 11).edgeFinset.card = 7 * (11 - 3) ∧ (KGLow.hairyKDelta 4 11).maxDegree = 11 :=
  ⟨K4D11.boundary_k4_d11.1, K4D11.boundary_k4_d11.2.1⟩
