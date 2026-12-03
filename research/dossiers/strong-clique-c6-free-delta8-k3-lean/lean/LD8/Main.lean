/-
  `LD8/Main.lean`: Main Theorem 1C (`k = 3`, `8 ≤ Δ`, `|C| ≤ 5Δ - 10`) for `C₆`-free graphs.
-/

import LD8.CaseU_Le2_D8
import LD8.CaseU3_D8
import LD8.CaseU4_D8
import LD8.CaseU5_D8
import LD3.TutteBerge

namespace LD8

open SimpleGraph CCKP43 LD3

section ClassicalBridge

open scoped Classical

private lemma c6free_strongClique_le_d8_cl {V : Type*} [Fintype V] (G : SimpleGraph V) {Δ : ℕ}
    (hΔ : 8 ≤ Δ)
    (hdeg : ∀ v, G.degree v ≤ Δ)
    (hC6 : IsC6Free G)
    (C : Finset (Sym2 V))
    (hS : IsStrongCliqueSet G C) :
    C.card ≤ 5 * Δ - 10 := by
  let H := edgeInducedGraph G C hS.1
  have hmatch : matchingNumber H ≤ 5 := matchingNumber_le_five G hC6 C hS
  obtain ⟨U, hU_TB, _⟩ := tutte_berge_exists H
  have hTB : U.card + compHalfSum H U ≤ 5 := by omega
  by_cases hle2 : U.card ≤ 2
  · exact case_U_le_2_d8 hΔ hdeg hC6 hS hle2 hTB
  · by_cases h3 : U.card = 3
    · exact case_U_eq_3_d8 G hΔ hdeg hC6 hS h3 hTB
    · by_cases h4 : U.card = 4
      · exact case_U_eq_4_d8 G hΔ hdeg hC6 hS h4 hTB
      · have h5 : U.card = 5 := by omega
        exact case_U_eq_5_d8 G hΔ hdeg hC6 hS h5 hTB

end ClassicalBridge

/-- **Theorem 1C (`k = 3`, `8 ≤ Δ`)**: In any finite `C₆`-free simple graph `G` with
    `8 ≤ Δ` and `G.maxDegree ≤ Δ`, every strong clique `C` of `E(G)` satisfies `C.card ≤ 5 * Δ - 10`. -/
theorem c6free_strongClique_le_d8 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : 8 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC6_raw : ¬∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 6)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 5 * Δ - 10 := by
  have hC6 : IsC6Free G := hC6_raw
  have hS : IsStrongCliqueSet G C :=
    ⟨hC_sub, fun e₁ he₁ e₂ he₂ =>
      (strongAdj_iff_lineGraph_edist_le_two G ⟨e₁, hC_sub e₁ he₁⟩ ⟨e₂, hC_sub e₂ he₂⟩).mpr
        (hC_dist e₁ he₁ e₂ he₂ (hC_sub e₁ he₁) (hC_sub e₂ he₂))⟩
  have hdeg_cl : ∀ (v : V) (inst : Fintype ↑(G.neighborSet v)),
      @SimpleGraph.degree V G v inst ≤ Δ := fun v inst => by
    convert (G.degree_le_maxDegree v).trans hmax; rfl
  exact c6free_strongClique_le_d8_cl G hΔ (fun v => hdeg_cl v _) hC6 C hS

/-- **Corollary (`Δ = G.maxDegree`, `8 ≤ G.maxDegree`)**: Every strong clique `C` in a `C₆`-free
    graph `G` with `8 ≤ G.maxDegree` has `C.card ≤ 5 * G.maxDegree - 10`. -/
theorem c6free_strongClique_le_maxDegree_d8 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hΔ : 8 ≤ G.maxDegree)
    (hC6 : ¬∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 6)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 5 * G.maxDegree - 10 :=
  c6free_strongClique_le_d8 G hΔ le_rfl hC6 C hC_sub hC_dist

/-- Specialization of Theorem 1C (`k = 3`, `8 ≤ Δ`) to `Fin N`. -/
theorem c6free_strongClique_le_fin_d8 {N Δ : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj]
    (hΔ : 8 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC6 : ¬∃ (u : Fin N) (p : G.Walk u u), p.IsCycle ∧ p.length = 6)
    (C : Finset (Sym2 (Fin N)))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 5 * Δ - 10 :=
  c6free_strongClique_le_d8 G hΔ hmax hC6 C hC_sub hC_dist

end LD8

#print axioms LD8.c6free_strongClique_le_d8
#print axioms LD8.c6free_strongClique_le_maxDegree_d8
#print axioms LD8.c6free_strongClique_le_fin_d8
