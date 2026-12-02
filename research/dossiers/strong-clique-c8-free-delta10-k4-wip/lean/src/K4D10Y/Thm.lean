module

public import K4D10Y.Main

/-!
K4D10Y.Thm — Theorem 1 at Δ = 10 (k = 4, bound 7(Δ − 3) = 49) in the K4D11.Main_D11 shape (main theorem, `maxDegree`
and `Fin N` variants), **conditional on `Big34_9`** (one 9-vertex exterior component in cell (3,4); still open).
native, Neon review pending.
-/

@[expose] public section
namespace K4D10Y
open SimpleGraph KGen

/-- **Theorem 1 at Δ = 10, conditional on `Big34_9`.** -/
theorem c8free_strongClique_le_d10_of_big9
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmax : G.maxDegree ≤ 10)
    (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    (h9 : ∀ [DecidableEq V] (hC : KGen.CCKP43M.IsStrongCliqueSet G C), Big34_9 G C hC) :
    C.card ≤ 7 * (10 - 3) := by
  have hdeg : ∀ x : V, G.degree x ≤ 10 := fun x => (G.degree_le_maxDegree x).trans hmax
  let _ : DecidableEq V := Classical.decEq V
  have hC_sc : KGen.CCKP43M.IsStrongCliqueSet G C :=
    ⟨hC_sub, fun e₁ he₁ e₂ he₂ =>
      (KGen.CCKP43M.strongAdj_iff_lineGraph_edist_le_two G
        ⟨e₁, hC_sub e₁ he₁⟩ ⟨e₂, hC_sub e₂ he₂⟩).mpr
        (hC_dist e₁ he₁ e₂ he₂ (hC_sub e₁ he₁) (hC_sub e₂ he₂))⟩
  exact le49_of_big9 G hC8 C hC_sc hdeg (h9 hC_sc)

/-- **`Δ = G.maxDegree` specialization (`G.maxDegree = 10`), conditional on `Big34_9`.** -/
theorem c8free_strongClique_le_maxDegree_d10_of_big9
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : G.maxDegree = 10)
    (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    (h9 : ∀ [DecidableEq V] (hC : KGen.CCKP43M.IsStrongCliqueSet G C), Big34_9 G C hC) :
    C.card ≤ 7 * (G.maxDegree - 3) := by
  rw [hΔ]; exact c8free_strongClique_le_d10_of_big9 G hΔ.le hC8 C hC_sub hC_dist h9

/-- **`Fin N` specialization (Δ = 10), conditional on `Big34_9`.** -/
theorem c8free_strongClique_le_fin_d10_of_big9
    {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hmax : G.maxDegree ≤ 10)
    (hC8 : ¬ ∃ (u : Fin N) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 (Fin N)))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    (h9 : ∀ (hC : KGen.CCKP43M.IsStrongCliqueSet G C), Big34_9 G C hC) :
    C.card ≤ 7 * (10 - 3) :=
  c8free_strongClique_le_d10_of_big9 G hmax hC8 C hC_sub hC_dist fun hC => by
    convert h9 hC

end K4D10Y
end

#print axioms K4D10Y.c8free_strongClique_le_d10_of_big9
#print axioms K4D10Y.c8free_strongClique_le_maxDegree_d10_of_big9
#print axioms K4D10Y.c8free_strongClique_le_fin_d10_of_big9
