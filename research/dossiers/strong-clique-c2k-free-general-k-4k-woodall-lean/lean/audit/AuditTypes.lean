module

import KGLow.Main
import KGLow.Sanity_HairyK
import KGLow.StabilityUnique

-- Independent Gate V5 type-signature audit (explicitly NO `open scoped Classical`,
-- `[DecidableEq V]` ONLY on `c2kfree_strongClique_stability*`).

section AuditV5

example : KGLow.threshR1 3 = 10 ∧ KGLow.threshR1 4 = 14 ∧
    KGLow.threshR1 8 = 30 ∧ KGLow.threshR1 9 = 34 ∧ KGLow.threshR1 10 = 40 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [KGLow.threshR1]

example {W : Type*} [Fintype W] [DecidableEq W] (F : SimpleGraph W) [DecidableRel F.Adj]
    (hn : 3 ≤ Fintype.card W)
    (he : Fintype.card W * Fintype.card W / 4 < F.edgeFinset.card)
    {ℓ : ℕ} (hℓ3 : 3 ≤ ℓ) (hℓ_hi : ℓ ≤ (Fintype.card W + 3) / 2) :
    ∃ (u : W) (p : F.Walk u u), p.IsCycle ∧ p.length = ℓ :=
  KGLow.woodall_thm4_cycles F hn he hℓ3 hℓ_hi

example {k : ℕ} (hk : 3 ≤ k)
    {W : Type*} [Fintype W] [DecidableEq W] (F : SimpleGraph W) [DecidableRel F.Adj]
    (hn : 4 * k - 3 ≤ Fintype.card W)
    (hC2k : ¬ ∃ (u : W) (p : F.Walk u u), p.IsCycle ∧ p.length = 2 * k) :
    F.edgeFinset.card ≤ Fintype.card W * Fintype.card W / 4 :=
  KGLow.woodall_thm4_c2kfree hk F hn hC2k

example {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : KGLow.threshR1 k ≤ Δ) (hW : KGLow.WoodallThm4Prop k)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ (2 * k - 1) * (Δ - k + 1) :=
  KGLow.c2kfree_strongClique_le_of_woodall G hk hΔ hW hmax hC2k C hC_sub hC_dist

example {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : KGLow.threshR1 k ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ (2 * k - 1) * (Δ - k + 1) :=
  KGLow.c2kfree_strongClique_le G hk hΔ hmax hC2k C hC_sub hC_dist

example {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hk9 : k ≤ 9) (hΔ : 4 * k - 2 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ (2 * k - 1) * (Δ - k + 1) :=
  KGLow.c2kfree_strongClique_le_4k_sub_2 G hk hk9 hΔ hmax hC2k C hC_sub hC_dist

example {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : max (4 * k - 2) (22 * k / 5 - 4) ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ (2 * k - 1) * (Δ - k + 1) :=
  KGLow.c2kfree_strongClique_le_max_form G hk hΔ hmax hC2k C hC_sub hC_dist

example {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 3 ≤ k) (hΔ : KGLow.threshR1 k ≤ G.maxDegree)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ (2 * k - 1) * (G.maxDegree - k + 1) :=
  KGLow.c2kfree_strongClique_le_maxDegree G hk hΔ hC2k C hC_sub hC_dist

example {N k Δ : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hk : 3 ≤ k) (hΔ : KGLow.threshR1 k ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : Fin N) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 (Fin N)))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ (2 * k - 1) * (Δ - k + 1) :=
  KGLow.c2kfree_strongClique_le_fin G hk hΔ hmax hC2k C hC_sub hC_dist

example {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 14 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 7 * (Δ - 3) :=
  KGLow.c8free_strongClique_le_d14 G hΔ hmax hC8 C hC_sub hC_dist

example {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : 14 ≤ G.maxDegree)
    (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 7 * (G.maxDegree - 3) :=
  KGLow.c8free_strongClique_le_maxDegree_d14 G hΔ hC8 C hC_sub hC_dist

example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : KGLow.threshR1 k + 1 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    (hbig : (2 * k - 2) * Δ - (2 * k - 1) * (k - 1) + (KGLow.threshR1 k + 1) ≤ C.card) :
    ∃ U : Finset V, U.card = 2 * k - 1 ∧
      (∀ u ∈ U, ∀ v ∈ U, u ≠ v → G.Adj u v) ∧
      (∀ e ∈ C, ∃ u ∈ U, u ∈ e) ∧
      (∀ w : V, w ∉ U → (U.filter fun u => G.Adj u w).card ≤ 1) ∧
      (∀ u ∈ U, (Finset.univ.filter fun w => w ∉ U ∧ s(u, w) ∈ C).card ≤ Δ - (2 * k - 2)) :=
  KGLow.c2kfree_strongClique_stability G hk hΔ hmax hC2k C hC_sub hC_dist hbig

example {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : KGLow.threshR1 k + 1 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    (heq : C.card = (2 * k - 1) * (Δ - k + 1)) :
    Nonempty (((SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).induce {v : V | ∃ w, s(v, w) ∈ C}) ≃g
      KGLow.hairyKDelta k Δ) :=
  KGLow.c2kfree_strongClique_unique_extremal G hk hΔ hmax hC2k C hC_sub hC_dist heq

example {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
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
      KGLow.hairyKDelta k Δ) :=
  KGLow.c2kfree_strongClique_unique_4k_sub_1 G hk hk9 hΔ hmax hC2k C hC_sub hC_dist heq

example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 15 ≤ Δ) (hmax : G.maxDegree ≤ Δ)
    (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    (hbig : 6 * Δ - 21 + 15 ≤ C.card) :
    ∃ U : Finset V, U.card = 7 ∧
      (∀ u ∈ U, ∀ v ∈ U, u ≠ v → G.Adj u v) ∧
      (∀ e ∈ C, ∃ u ∈ U, u ∈ e) ∧
      (∀ w : V, w ∉ U → (U.filter fun u => G.Adj u w).card ≤ 1) ∧
      (∀ u ∈ U, (Finset.univ.filter fun w => w ∉ U ∧ s(u, w) ∈ C).card ≤ Δ - 6) :=
  KGLow.c8free_strongClique_stability_d15 G hΔ hmax hC8 C hC_sub hC_dist hbig

example {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 15 ≤ Δ) (hmax : G.maxDegree ≤ Δ)
    (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    (heq : C.card = 7 * (Δ - 3)) :
    Nonempty (((SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).induce {v : V | ∃ w, s(v, w) ∈ C}) ≃g
      KGLow.hairyKDelta 4 Δ) :=
  KGLow.c8free_strongClique_unique_d15 G hΔ hmax hC8 C hC_sub hC_dist heq

example (k Δ : ℕ) (hk : 3 ≤ k) (hΔ : KGLow.threshR1 k ≤ Δ) :
    (KGLow.hairyKDelta k Δ).edgeFinset.card = (2 * k - 1) * (Δ - k + 1) ∧
    (KGLow.hairyKDelta k Δ).edgeFinset.card ≤
      (2 * k - 1) * ((KGLow.hairyKDelta k Δ).maxDegree - k + 1) :=
  KGLow.hairyKDelta_attains_theoremR1 k Δ hk hΔ

example :
    (KGLow.hairyKDelta 3 10).edgeFinset.card = 40 ∧
    (KGLow.hairyKDelta 3 10).maxDegree = 10 ∧
    (KGLow.hairyKDelta 3 10).edgeFinset.card ≤ 5 * ((KGLow.hairyKDelta 3 10).maxDegree - 3 + 1) :=
  KGLow.boundary_k3_d10

example :
    (KGLow.hairyKDelta 4 14).edgeFinset.card = 77 ∧
    (KGLow.hairyKDelta 4 14).maxDegree = 14 ∧
    (KGLow.hairyKDelta 4 14).edgeFinset.card ≤ 7 * ((KGLow.hairyKDelta 4 14).maxDegree - 4 + 1) :=
  KGLow.boundary_k4_d14

example :
    (KGLow.hairyKDelta 8 30).edgeFinset.card = 345 ∧
    (KGLow.hairyKDelta 8 30).maxDegree = 30 ∧
    (KGLow.hairyKDelta 8 30).edgeFinset.card ≤ 15 * ((KGLow.hairyKDelta 8 30).maxDegree - 8 + 1) :=
  KGLow.boundary_k8_d30

example :
    (KGLow.hairyKDelta 9 34).edgeFinset.card = 442 ∧
    (KGLow.hairyKDelta 9 34).maxDegree = 34 ∧
    (KGLow.hairyKDelta 9 34).edgeFinset.card ≤ 17 * ((KGLow.hairyKDelta 9 34).maxDegree - 9 + 1) :=
  KGLow.boundary_k9_d34

example :
    (KGLow.hairyKDelta 10 40).edgeFinset.card = 589 ∧
    (KGLow.hairyKDelta 10 40).maxDegree = 40 ∧
    (KGLow.hairyKDelta 10 40).edgeFinset.card ≤ 19 * ((KGLow.hairyKDelta 10 40).maxDegree - 10 + 1) :=
  KGLow.boundary_k10_d40

example (k Δ : ℕ) (hk : 3 ≤ k) (hΔ : KGLow.threshR1 k ≤ Δ) :
    (⊥ : SimpleGraph (Fin 0)).maxDegree ≤ Δ ∧
    (∅ : Finset (Sym2 (Fin 0))).card ≤ (2 * k - 1) * (Δ - k + 1) :=
  KGLow.empty_graph_nonvacuity k Δ hk hΔ

end AuditV5
