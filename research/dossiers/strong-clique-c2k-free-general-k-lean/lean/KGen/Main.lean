module

public import KGen.LargeD_Step3
public import KGen.SmallD_Refute

/-!
  #25 `KGen.Main`: Theorem A1 (`k ≥ 3`, `5 * k - 2 ≤ Δ` unconditional linear strong-clique bound)
  and its `maxDegree` and `Fin N` specializations.

  Note: `open scoped Classical` is strictly excluded from public signatures so all theorems
  use the caller's `[DecidableRel G.Adj]` directly.
-/

namespace KGen

open SimpleGraph

@[expose] public section

/-- **Theorem A1 (`k ≥ 3`, `5k - 2 ≤ Δ`, Unconditional Pure Mathlib):**
    In any finite `C_{2k}`-free simple graph `G` with `G.maxDegree ≤ Δ` and `5 * k - 2 ≤ Δ`,
    every strong clique `C` of `E(G)` (pairwise `G.lineGraph.edist ≤ 2`) satisfies
    `C.card ≤ (2 * k - 1) * (Δ - k + 1)`. -/
theorem c2kfree_strongClique_le
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : 5 * k - 2 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ (2 * k - 1) * (Δ - k + 1) := by
  have hdeg : ∀ x : V, G.degree x ≤ Δ := fun x => (G.degree_le_maxDegree x).trans hmax
  let _ : DecidableEq V := Classical.decEq V
  have hC_sc : CCKP43M.IsStrongCliqueSet G C :=
    ⟨hC_sub, fun e₁ he₁ e₂ he₂ =>
      (CCKP43M.strongAdj_iff_lineGraph_edist_le_two G
        ⟨e₁, hC_sub e₁ he₁⟩ ⟨e₂, hC_sub e₂ he₂⟩).mpr
        (hC_dist e₁ he₁ e₂ he₂ (hC_sub e₁ he₁) (hC_sub e₂ he₂))⟩
  obtain ⟨U, hUT⟩ := tutte_berge_exists_strongClique G hk hC2k C hC_sc
  by_cases hkT : k - 1 ≤ 2 * compHalfSum (edgeInducedGraph G C hC_sub) U
  · exact largeD_bound G C hC_sub U hk hΔ hUT hkT (fun x _ => hdeg x)
  · exact smallD_refute G C hk hΔ hC2k hC_sc U hUT (by omega) (fun x _ => hdeg x)

/-- **Corollary (`Δ = G.maxDegree`, `5k - 2 ≤ G.maxDegree`):** -/
theorem c2kfree_strongClique_le_maxDegree
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 3 ≤ k) (hΔ : 5 * k - 2 ≤ G.maxDegree)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ (2 * k - 1) * (G.maxDegree - k + 1) :=
  c2kfree_strongClique_le G hk hΔ le_rfl hC2k C hC_sub hC_dist

/-- **Fin Specialization (`V = Fin N`):** -/
theorem c2kfree_strongClique_le_fin
    {N k Δ : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hk : 3 ≤ k) (hΔ : 5 * k - 2 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : Fin N) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 (Fin N)))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ (2 * k - 1) * (Δ - k + 1) :=
  c2kfree_strongClique_le G hk hΔ hmax hC2k C hC_sub hC_dist

end

end KGen
