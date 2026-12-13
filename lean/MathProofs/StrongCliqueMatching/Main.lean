import MathProofs.StrongCliqueMatching.Cycle
import MathProofs.StrongCliqueMatching.AlternatingPath

/-!
# Cho–Choi–Kim–Park Lemma 4.3

All statements concern an ordinary matching. The host graph may be infinite.
-/

namespace CCKP43

open scoped Classical
open SimpleGraph

/-- **Corrected CCKP Lemma 4.3 (positive form, `StrongAdj`):**
    If `M` is a matching and strong clique of `G` with `M.card = 2 * k` and `3 ≤ k`,
    then `G` contains a simple cycle (`Walk.IsCycle`) of length `2 * k`. -/
theorem cckp_lemma43 {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {k : ℕ}
    (hk : 3 ≤ k)
    (hM : IsMatchingSet G M)
    (hS : IsStrongCliqueSet G M)
    (hcard : M.card = 2 * k) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k := by
  by_contra hC2k
  obtain ⟨x, hx, W, hW, hWcard⟩ := exists_large_transversal hk hM hS hcard
  have hW_indep : ∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v := fun u hu v hv huv =>
    hC2k (claim44_transversal_indep hk hM hS hcard hx hW ⟨u, hu, v, hv, huv⟩)
  have hW'_indep : ∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj (mate M u) (mate M v) := fun u hu v hv huv =>
    hC2k (claim46_transversal_indep hk hM hS hcard hx hW (by omega) ⟨u, hu, v, hv, huv⟩)
  exact hC2k (bipartite_matching_cycle hk hM hS hx hW.1 hW.2 hWcard hW_indep hW'_indep)

/-- **Corrected CCKP Lemma 4.3 (contrapositive, `StrongAdj` form, `M ⊆ C`):**
    In any `C_{2k}`-free graph (`k ≥ 3`), every matching `M ⊆ C` inside a strong clique `C`
    has cardinality at most `2 * k - 1`. -/
theorem cckp_lemma43_card_le {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 3 ≤ k)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C M : Finset (Sym2 V))
    (hC : IsStrongCliqueSet G C)
    (hMC : M ⊆ C)
    (hM : IsMatchingSet G M) :
    M.card ≤ 2 * k - 1 := by
  by_contra hlt
  have hge : 2 * k ≤ M.card := by omega
  obtain ⟨M₀, hM₀_sub, hM₀_card⟩ := Finset.exists_subset_card_eq hge
  exact hC2k (cckp_lemma43 hk (hM.subset hM₀_sub) (hC.subset (hM₀_sub.trans hMC)) hM₀_card)

/-- **Headline Pure-Mathlib Statement (general vertex type `V`, `lineGraph.edist ≤ 2`):**
    The matching condition is spelled out as pairwise disjointness of edges in `M`. -/
theorem cckp_lemma43_mathlib {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 3 ≤ k)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C M : Finset (Sym2 V))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 V) (_h₁ : e₁ ∈ C) (e₂ : Sym2 V) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    (hMC : M ⊆ C)
    (hM_disj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, ∀ v : V, v ∈ e₁ → v ∈ e₂ → e₁ = e₂) :
    M.card ≤ 2 * k - 1 := by
  have hC_sc : IsStrongCliqueSet G C := by
    refine ⟨hC_edges, fun e₁ he₁ e₂ he₂ => ?_⟩
    exact (strongAdj_iff_lineGraph_edist_le_two G
      ⟨e₁, hC_edges e₁ he₁⟩ ⟨e₂, hC_edges e₂ he₂⟩).mpr
      (hC_strong e₁ he₁ e₂ he₂ (hC_edges e₁ he₁) (hC_edges e₂ he₂))
  have hM_set : IsMatchingSet G M := ⟨fun e he => hC_edges e (hMC he), hM_disj⟩
  exact cckp_lemma43_card_le G hk hC2k C M hC_sc hMC hM_set

/-- The bound for a graph on `Fin N`. -/
theorem cckp_lemma43_fin {N k : ℕ} (G : SimpleGraph (Fin N)) (hk : 3 ≤ k)
    (hC2k : ¬ ∃ (u : Fin N) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C M : Finset (Sym2 (Fin N)))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 (Fin N)) (_h₁ : e₁ ∈ C) (e₂ : Sym2 (Fin N)) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    (hMC : M ⊆ C)
    (hM_disj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, ∀ v : Fin N, v ∈ e₁ → v ∈ e₂ → e₁ = e₂) :
    M.card ≤ 2 * k - 1 :=
  cckp_lemma43_mathlib G hk hC2k C M hC_edges hC_strong hMC hM_disj

/-- **Mathlib `SimpleGraph.Subgraph.IsMatching` Form:**
    Any matching subgraph `S` whose edge set is contained in a strong clique `C` of a `C_{2k}`-free
    graph (`k ≥ 3`) has at most `2 * k - 1` edges. -/
theorem cckp_lemma43_subgraph {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 3 ≤ k)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 V) (_h₁ : e₁ ∈ C) (e₂ : Sym2 V) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    (S : G.Subgraph) (hS : S.IsMatching)
    (hSC : S.edgeSet ⊆ (C : Set (Sym2 V))) :
    (C.filter fun e => e ∈ S.edgeSet).card ≤ 2 * k - 1 := by
  let _ := hSC
  let M := C.filter fun e => e ∈ S.edgeSet
  have hMC : M ⊆ C := Finset.filter_subset _ C
  have hM_set : IsMatchingSet G M :=
    isMatchingSet_of_subgraph_isMatching hS (fun e he => (Finset.mem_filter.mp he).2)
  have hC_sc : IsStrongCliqueSet G C := by
    refine ⟨hC_edges, fun e₁ he₁ e₂ he₂ => ?_⟩
    exact (strongAdj_iff_lineGraph_edist_le_two G
      ⟨e₁, hC_edges e₁ he₁⟩ ⟨e₂, hC_edges e₂ he₂⟩).mpr
      (hC_strong e₁ he₁ e₂ he₂ (hC_edges e₁ he₁) (hC_edges e₂ he₂))
  exact cckp_lemma43_card_le G hk hC2k C M hC_sc hMC hM_set

end CCKP43
