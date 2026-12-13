module

import KGen.Main
import KGen.Sanity_HairyK
import KGen.StabilityUnique

-- Independent Gate V5 type-signature audit (explicitly NO `open scoped Classical`).

section AuditV5

example {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : 5 * k - 2 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ (2 * k - 1) * (Δ - k + 1) :=
  KGen.c2kfree_strongClique_le G hk hΔ hmax hC2k C hC_sub hC_dist

example {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 3 ≤ k) (hΔ : 5 * k - 2 ≤ G.maxDegree)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ (2 * k - 1) * (G.maxDegree - k + 1) :=
  KGen.c2kfree_strongClique_le_maxDegree G hk hΔ hC2k C hC_sub hC_dist

example {N k Δ : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hk : 3 ≤ k) (hΔ : 5 * k - 2 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : Fin N) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 (Fin N)))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ (2 * k - 1) * (Δ - k + 1) :=
  KGen.c2kfree_strongClique_le_fin G hk hΔ hmax hC2k C hC_sub hC_dist

example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : 5 * k - 1 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    (hbig : (2 * k - 2) * Δ - (2 * k - 1) * (k - 1) + (5 * k - 1) ≤ C.card) :
    ∃ U : Finset V, U.card = 2 * k - 1 ∧
      (∀ u ∈ U, ∀ v ∈ U, u ≠ v → G.Adj u v) ∧
      (∀ e ∈ C, ∃ u ∈ U, u ∈ e) ∧
      (∀ w : V, w ∉ U → (U.filter fun u => G.Adj u w).card ≤ 1) ∧
      (∀ u ∈ U, (Finset.univ.filter fun w => w ∉ U ∧ s(u, w) ∈ C).card ≤ Δ - (2 * k - 2)) :=
  KGen.c2kfree_strongClique_stability G hk hΔ hmax hC2k C hC_sub hC_dist hbig

example {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : 5 * k - 1 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    (heq : C.card = (2 * k - 1) * (Δ - k + 1)) :
    Nonempty (((SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).induce {v : V | ∃ w, s(v, w) ∈ C}) ≃g
      KGen.hairyKDelta k Δ) :=
  KGen.c2kfree_strongClique_unique_extremal G hk hΔ hmax hC2k C hC_sub hC_dist heq

example (k Δ : ℕ) (hk : 3 ≤ k) (hΔ : 2 * k - 1 ≤ Δ) :
    (KGen.hairyKDelta k Δ).maxDegree = Δ ∧
    (¬ ∃ (u : Fin ((2 * k - 1) * (Δ + 3 - 2 * k))) (p : (KGen.hairyKDelta k Δ).Walk u u),
      p.IsCycle ∧ p.length = 2 * k) ∧
    (∀ e ∈ (KGen.hairyKDelta k Δ).edgeFinset, e ∈ (KGen.hairyKDelta k Δ).edgeSet) ∧
    (∀ e₁ ∈ (KGen.hairyKDelta k Δ).edgeFinset, ∀ e₂ ∈ (KGen.hairyKDelta k Δ).edgeFinset,
      ∀ (he₁ : e₁ ∈ (KGen.hairyKDelta k Δ).edgeSet) (he₂ : e₂ ∈ (KGen.hairyKDelta k Δ).edgeSet),
      (KGen.hairyKDelta k Δ).lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) ∧
    (KGen.hairyKDelta k Δ).edgeFinset.card = (2 * k - 1) * (Δ - k + 1) :=
  KGen.hairyKDelta_sharp k Δ hk hΔ

example (k Δ : ℕ) (hk : 3 ≤ k) (hΔ : 5 * k - 2 ≤ Δ) :
    (KGen.hairyKDelta k Δ).edgeFinset.card = (2 * k - 1) * (Δ - k + 1) ∧
    (KGen.hairyKDelta k Δ).edgeFinset.card ≤
      (2 * k - 1) * ((KGen.hairyKDelta k Δ).maxDegree - k + 1) :=
  KGen.hairyKDelta_attains_theoremA1 k Δ hk hΔ

example :
    (KGen.hairyKDelta 3 13).edgeFinset.card = 55 ∧
    (KGen.hairyKDelta 3 13).maxDegree = 13 ∧
    (KGen.hairyKDelta 3 13).edgeFinset.card ≤ 5 * ((KGen.hairyKDelta 3 13).maxDegree - 3 + 1) :=
  KGen.boundary_k3_d13

example :
    (KGen.hairyKDelta 4 18).edgeFinset.card = 105 ∧
    (KGen.hairyKDelta 4 18).maxDegree = 18 ∧
    (KGen.hairyKDelta 4 18).edgeFinset.card ≤ 7 * ((KGen.hairyKDelta 4 18).maxDegree - 4 + 1) :=
  KGen.boundary_k4_d18

example (k Δ : ℕ) (hk : 3 ≤ k) (hΔ : 5 * k - 2 ≤ Δ) :
    (⊥ : SimpleGraph (Fin 0)).maxDegree ≤ Δ ∧
    (∅ : Finset (Sym2 (Fin 0))).card ≤ (2 * k - 1) * (Δ - k + 1) :=
  KGen.empty_graph_nonvacuity k Δ hk hΔ

end AuditV5
