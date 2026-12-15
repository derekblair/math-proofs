/-
  `LD10/Main.lean`: Assembly of Target Theorem 1B (`Δ ≥ 10`, `k = 3`, `5 * Δ - 10`) into the
  three pure-Mathlib statements (`c6free_strongClique_le_d10`, `c6free_strongClique_le_maxDegree_d10`,
  `c6free_strongClique_le_fin_d10`), with `DecidableRel` isolation via `Nat.card` matching `LD3/Main.lean`.
-/

import LD3.TutteBerge
import LD3.KST
import LD10.CaseU4_D10
import LD10.CaseU5_Algebra_D10

namespace LD10

open SimpleGraph

section ClassicalAssembly

open scoped Classical
open CCKP43 LD3

private theorem c6free_strongClique_le_d10_classical {V : Type*} [Fintype V] (G : SimpleGraph V)
    {Δ : ℕ} (hΔ : 10 ≤ Δ) (hdeg : ∀ v : V, Nat.card (G.neighborSet v) ≤ Δ)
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
  · exact case_U_le_3 hΔ hdeg' hC6 hS h3 (by change U.card + compHalfSum H U ≤ 5; omega)
  · rcases (by omega : U.card = 4 ∨ U.card = 5) with h4 | h5
    · exact case_U_eq_4_d10 hΔ hdeg' hC6 hS h4 (by change compHalfSum H U ≤ 1; omega)
    · exact case_U_eq_5_d10 hΔ hdeg' hC6 hS h5 (by change compHalfSum H U = 0; omega)

end ClassicalAssembly

/-- **Target Theorem 1B (General Finite Vertex Type `V`, Pure Mathlib Statement):**
    Every finite simple `C₆`-free graph `G` with `G.maxDegree ≤ Δ` and `10 ≤ Δ`
    has every strong clique `C` (`lineGraph.edist ≤ 2`) of cardinality at most `5 * Δ - 10`. -/
theorem c6free_strongClique_le_d10 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 10 ≤ Δ) (hdeg : G.maxDegree ≤ Δ)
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
  exact c6free_strongClique_le_d10_classical G hΔ hdeg_nat hC6 C hC_edges hC_strong

/-- **Direct `maxDegree` Corollary:**
    For any finite simple `C₆`-free graph `G` with `10 ≤ G.maxDegree`,
    every strong clique `C` has `C.card ≤ 5 * G.maxDegree - 10`. -/
theorem c6free_strongClique_le_maxDegree_d10 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : 10 ≤ G.maxDegree)
    (hC6 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 6)
    (C : Finset (Sym2 V))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 V) (_h₁ : e₁ ∈ C) (e₂ : Sym2 V) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 5 * G.maxDegree - 10 :=
  c6free_strongClique_le_d10 G hΔ le_rfl hC6 C hC_edges hC_strong

/-- **`SimpleGraph (Fin N)` Specialization (matching `LD3.c6free_strongClique_le_fin`):** -/
theorem c6free_strongClique_le_fin_d10 {N Δ : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hΔ : 10 ≤ Δ) (hdeg : G.maxDegree ≤ Δ)
    (hC6 : ¬ ∃ (u : Fin N) (p : G.Walk u u), p.IsCycle ∧ p.length = 6)
    (C : Finset (Sym2 (Fin N)))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 (Fin N)) (_h₁ : e₁ ∈ C) (e₂ : Sym2 (Fin N)) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 5 * Δ - 10 :=
  c6free_strongClique_le_d10 G hΔ hdeg hC6 C hC_edges hC_strong

#print axioms c6free_strongClique_le_d10
#print axioms c6free_strongClique_le_maxDegree_d10
#print axioms c6free_strongClique_le_fin_d10

end LD10