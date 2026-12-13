module

public import K4D13.Sanity_HairyK
public import K4D13.StabilityUnique_D13

/-! Independent restatement of the headline in plain Mathlib terms (no K4D13/KGen/KGLow definitions,
no `open Classical`); `example`s typecheck only if the K4D13 theorem has exactly this content. -/

example : ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ},
    13 ≤ Δ → G.maxDegree ≤ Δ →
    (¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8) →
    ∀ (C : Finset (Sym2 V)), (∀ e ∈ C, e ∈ G.edgeSet) →
    (∀ e₁ ∈ C, ∀ e₂ ∈ C, ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) →
    C.card ≤ 7 * (Δ - 3) :=
  by
    intro V _ G _ Δ hΔ hmax hC8 C hs hd
    exact K4D13.c8free_strongClique_le_d13 G hΔ hmax hC8 C hs hd

#check @K4D13.c8free_strongClique_le_d13
#check @K4D13.c8free_strongClique_le_maxDegree_d13
#check @K4D13.c8free_strongClique_le_fin_d13
#check @K4D13.boundary_k4_d13
#check @K4D13.c8free_strongClique_unique_d13
