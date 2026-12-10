/-
  `LD3/Main.lean`: Assembly of Steps 1–7 into the three pure-Mathlib Target Theorem 1A
  statements (`c6free_strongClique_le`, `c6free_strongClique_le_maxDegree`,
  `c6free_strongClique_le_fin`), with `MAJOR-4` `DecidableRel` isolation via `Nat.card`.
-/

import LD3.TutteBerge
import LD3.KST
import LD3.CaseU4
import LD3.CaseU5_Algebra

namespace LD3

open SimpleGraph

section ClassicalAssembly

open scoped Classical
open CCKP43

private theorem c6free_strongClique_le_classical {V : Type*} [Fintype V] (G : SimpleGraph V)
    {Δ : ℕ} (hΔ : 11 ≤ Δ) (hdeg : ∀ v : V, Nat.card (G.neighborSet v) ≤ Δ)
    (hC6 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 6)
    (C : Finset (Sym2 V))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 V) (_h₁ : e₁ ∈ C) (e₂ : Sym2 V) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 5 * Δ - 10 := by
  have hdeg' : ∀ v : V, G.degree v ≤ Δ := fun v => by
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
    exact hdeg v
  have hS : IsStrongCliqueSet G C := by
    refine ⟨hC_edges, fun e₁ he₁ e₂ he₂ => ?_⟩
    exact (strongAdj_iff_lineGraph_edist_le_two G
      ⟨e₁, hC_edges e₁ he₁⟩ ⟨e₂, hC_edges e₂ he₂⟩).mpr
      (hC_strong e₁ he₁ e₂ he₂ (hC_edges e₁ he₁) (hC_edges e₂ he₂))
  set H := edgeInducedGraph G C hS.1
  have hμ : matchingNumber H ≤ 5 := matchingNumber_le_five G hC6 C hS
  obtain ⟨U, hTB, _⟩ := tutte_berge_exists H
  have hTB5 : U.card + compHalfSum H U ≤ 5 := by omega
  by_cases h3 : U.card ≤ 3
  · exact case_U_le_3 (by omega) hdeg' hC6 hS h3 (by change U.card + compHalfSum H U ≤ 5; omega)
  · rcases (by omega : U.card = 4 ∨ U.card = 5) with h4 | h5
    · exact case_U_eq_4 hΔ hdeg' hC6 hS h4 (by change compHalfSum H U ≤ 1; omega)
    · exact case_U_eq_5 hΔ hdeg' hC6 hS h5 (by change compHalfSum H U = 0; omega)

end ClassicalAssembly

/-- **Target Theorem 1A (General Finite Vertex Type `V`, Pure Mathlib Statement):**
    Every finite simple `C₆`-free graph `G` with `G.maxDegree ≤ Δ` and `11 ≤ Δ`
    has every strong clique `C` (`lineGraph.edist ≤ 2`) of cardinality at most `5 * Δ - 10`. -/
theorem c6free_strongClique_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 11 ≤ Δ) (hdeg : G.maxDegree ≤ Δ)
    (hC6 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 6)
    (C : Finset (Sym2 V))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 V) (_h₁ : e₁ ∈ C) (e₂ : Sym2 V) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 5 * Δ - 10 := by
  have hdeg_nat : ∀ v : V, Nat.card (G.neighborSet v) ≤ Δ := fun v => by
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
    exact (G.degree_le_maxDegree v).trans hdeg
  exact c6free_strongClique_le_classical G hΔ hdeg_nat hC6 C hC_edges hC_strong

/-- **Direct `maxDegree` Corollary:**
    For any finite simple `C₆`-free graph `G` with `11 ≤ G.maxDegree`,
    every strong clique `C` has `C.card ≤ 5 * G.maxDegree - 10`. -/
theorem c6free_strongClique_le_maxDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : 11 ≤ G.maxDegree)
    (hC6 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 6)
    (C : Finset (Sym2 V))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 V) (_h₁ : e₁ ∈ C) (e₂ : Sym2 V) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 5 * G.maxDegree - 10 :=
  c6free_strongClique_le G hΔ le_rfl hC6 C hC_edges hC_strong

/-- **`SimpleGraph (Fin N)` Specialization (matching `CCKP43.cckp_lemma43_fin`):** -/
theorem c6free_strongClique_le_fin {N Δ : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hΔ : 11 ≤ Δ) (hdeg : G.maxDegree ≤ Δ)
    (hC6 : ¬ ∃ (u : Fin N) (p : G.Walk u u), p.IsCycle ∧ p.length = 6)
    (C : Finset (Sym2 (Fin N)))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 (Fin N)) (_h₁ : e₁ ∈ C) (e₂ : Sym2 (Fin N)) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 5 * Δ - 10 :=
  c6free_strongClique_le G hΔ hdeg hC6 C hC_edges hC_strong

#print axioms c6free_strongClique_le
#print axioms c6free_strongClique_le_maxDegree
#print axioms c6free_strongClique_le_fin

end LD3
