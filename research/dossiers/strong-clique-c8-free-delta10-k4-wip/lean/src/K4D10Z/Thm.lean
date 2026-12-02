module

public import K4D10Y.Thm
import K4D10Z.Big9

/-!
K4D10Z.Thm — **Theorem 1 at Δ = 10 (k = 4): a strong clique of a C₈-free graph with maximum degree ≤ 10 has at most
7(Δ − 3) = 49 edges**, unconditionally: the conditional K4D10Y.Thm theorems with `Big34_9` discharged by
`K4D10Z.big34_9_holds`. Statement shape as K4D11.Main_D11 (main theorem, `maxDegree` and `Fin N` variants).
native, Neon review pending.
-/

@[expose] public section
namespace K4D10Z
open SimpleGraph KGen

theorem isC2kFree_of {V : Type*} {G : SimpleGraph V} (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8) :
    IsC2kFree G 4 := fun ⟨u, p, hp, hl⟩ => hC8 ⟨u, p, hp, by simpa using hl⟩

/-- **Theorem 1 at Δ = 10.** -/
theorem c8free_strongClique_le_d10
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmax : G.maxDegree ≤ 10)
    (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 7 * (10 - 3) :=
  K4D10Y.c8free_strongClique_le_d10_of_big9 G hmax hC8 C hC_sub hC_dist fun hC =>
    big34_9_holds G (isC2kFree_of hC8) C hC fun x => (G.degree_le_maxDegree x).trans hmax

/-- **`Δ = G.maxDegree` specialization (`G.maxDegree = 10`).** -/
theorem c8free_strongClique_le_maxDegree_d10
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : G.maxDegree = 10)
    (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 7 * (G.maxDegree - 3) := by
  rw [hΔ]; exact c8free_strongClique_le_d10 G hΔ.le hC8 C hC_sub hC_dist

/-- **`Fin N` specialization (Δ = 10).** -/
theorem c8free_strongClique_le_fin_d10
    {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hmax : G.maxDegree ≤ 10)
    (hC8 : ¬ ∃ (u : Fin N) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 (Fin N)))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 7 * (10 - 3) :=
  c8free_strongClique_le_d10 G hmax hC8 C hC_sub hC_dist

end K4D10Z
end

#print axioms K4D10Z.big34_9_holds
#print axioms K4D10Z.c8free_strongClique_le_d10
#print axioms K4D10Z.c8free_strongClique_le_maxDegree_d10
#print axioms K4D10Z.c8free_strongClique_le_fin_d10
