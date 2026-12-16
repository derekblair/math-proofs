module

public import K4D13.Wall1_D13
public import K4D13.Wall2_D13

/-!
  #8 `K4D13.Main`: **UNCONDITIONAL Theorem 1** (`k = 4, Δ ≥ 13`), proving
  `c8free_strongClique_le_d13`, `c8free_strongClique_le_maxDegree_d13`, and
  `c8free_strongClique_le_fin_d13` (pure Mathlib, **E1**-clean, zero `open scoped Classical`).
-/

namespace K4D13

open SimpleGraph

@[expose] public section

/-- **Theorem 1 (`k = 4, Δ ≥ 13`, Unconditional Pure Mathlib):**
    In any finite `C_8`-free simple graph `G` with `G.maxDegree ≤ Δ` and `13 ≤ Δ`,
    every strong clique `C` of `E(G)` (pairwise `G.lineGraph.edist ≤ 2`) satisfies
    `C.card ≤ 7 * (Δ - 3)`. -/
theorem c8free_strongClique_le_d13
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 13 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 7 * (Δ - 3) := by
  have hdeg : ∀ x : V, G.degree x ≤ Δ := fun x => (G.degree_le_maxDegree x).trans hmax
  let _ : DecidableEq V := Classical.decEq V
  have hC_sc : KGen.CCKP43M.IsStrongCliqueSet G C :=
    ⟨hC_sub, fun e₁ he₁ e₂ he₂ =>
      (KGen.CCKP43M.strongAdj_iff_lineGraph_edist_le_two G
        ⟨e₁, hC_sub e₁ he₁⟩ ⟨e₂, hC_sub e₂ he₂⟩).mpr
        (hC_dist e₁ he₁ e₂ he₂ (hC_sub e₁ he₁) (hC_sub e₂ he₂))⟩
  obtain ⟨U, hUT⟩ := KGen.tutte_berge_exists_strongClique G (by decide : 3 ≤ 4) hC8 C hC_sc
  by_cases hT4 : 4 ≤ KGen.compHalfSum (KGen.edgeInducedGraph G C hC_sub) U
  · exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _)
      (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _)
        (wall1_T_ge_4_bound_slack G hΔ hC8 C hC_sub U (fun x _ => hdeg x) hUT hT4))))
  · by_cases hT3 : KGen.compHalfSum (KGen.edgeInducedGraph G C hC_sub) U = 3
    · exact (wall1_T_eq_3_dispatch G hΔ hC8 C hC_sc hdeg U hUT hT3).1
    · by_contra hgt
      have hlow : 7 * (Δ - 3) + 1 ≤ C.card := by omega
      exact smallT_refute_d13 G hΔ hC8 C hC_sc U (fun x _ => hdeg x) hUT (by omega) hlow

/-- **`Δ = G.maxDegree` Specialization (`k = 4, 13 ≤ G.maxDegree`, Unconditional):** -/
theorem c8free_strongClique_le_maxDegree_d13
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : 13 ≤ G.maxDegree)
    (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 7 * (G.maxDegree - 3) :=
  c8free_strongClique_le_d13 G hΔ le_rfl hC8 C hC_sub hC_dist

/-- **`Fin N` Specialization (`V = Fin N`, `k = 4, 13 ≤ Δ`, Unconditional):** -/
theorem c8free_strongClique_le_fin_d13
    {N Δ : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hΔ : 13 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC8 : ¬ ∃ (u : Fin N) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 (Fin N)))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 7 * (Δ - 3) :=
  c8free_strongClique_le_d13 G hΔ hmax hC8 C hC_sub hC_dist

end
end K4D13
