import Mathlib.Data.Set.Card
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

/-- The direct cycle theorem in Mathlib terminology. The matching may be larger than
the required cycle. Distances are in the line graph of the entire host graph. -/
theorem cckp_lemma43_cycle {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 3 ≤ k)
    (M : Finset (Sym2 V))
    (hE : ∀ e ∈ M, e ∈ G.edgeSet)
    (hclose : ∀ (e : Sym2 V) (he : e ∈ M) (f : Sym2 V) (hf : f ∈ M),
      G.lineGraph.edist ⟨e, hE e he⟩ ⟨f, hE f hf⟩ ≤ 2)
    (hdisj : ∀ e ∈ M, ∀ f ∈ M, ∀ v : V, v ∈ e → v ∈ f → e = f)
    (hsize : 2 * k ≤ M.card) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k := by
  have hM : IsMatchingSet G M := ⟨hE, hdisj⟩
  have hS : IsStrongCliqueSet G M :=
    ⟨hE, fun e he f hf =>
      (strongAdj_iff_lineGraph_edist_le_two G ⟨e, hE e he⟩ ⟨f, hE f hf⟩).mpr
        (hclose e he f hf)⟩
  obtain ⟨T, hT, ht⟩ := Finset.exists_subset_card_eq hsize
  exact cckp_lemma43 hk (hM.subset hT) (hS.subset hT) ht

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
  by_contra hlt
  exact hC2k (cckp_lemma43_cycle G hk M (fun e he => hC_edges e (hMC he))
    (fun e he f hf => hC_strong e (hMC he) f (hMC hf) _ _) hM_disj (by omega))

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

/-- The cardinal bound on the edge set itself. Neither the strong clique nor the
matching subgraph is assumed finite. In particular the conclusion forces finiteness. -/
theorem cckp_lemma43_subgraph_encard {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 3 ≤ k)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Set (Sym2 V)) (hE : C ⊆ G.edgeSet)
    (hclose : ∀ (e : Sym2 V) (he : e ∈ C) (f : Sym2 V) (hf : f ∈ C),
      G.lineGraph.edist ⟨e, hE he⟩ ⟨f, hE hf⟩ ≤ 2)
    (S : G.Subgraph) (hS : S.IsMatching) (hSC : S.edgeSet ⊆ C) :
    S.edgeSet.encard ≤ ↑(2 * k - 1) := by
  have bound (T : Finset (Sym2 V)) (hT : (T : Set (Sym2 V)) ⊆ S.edgeSet) :
      T.card ≤ 2 * k - 1 := by
    have ht : IsMatchingSet G T := isMatchingSet_of_subgraph_isMatching hS (fun _ h => hT h)
    by_contra hlt
    exact hC2k (cckp_lemma43_cycle G hk T ht.1
      (fun e he f hf => hclose e (hSC (hT he)) f (hSC (hT hf))) ht.2 (by omega))
  rcases S.edgeSet.finite_or_infinite with h | h
  · refine Set.encard_le_coe_iff_finite_ncard_le.mpr ⟨h, ?_⟩
    rw [Set.ncard_eq_toFinset_card _ h]
    exact bound h.toFinset (by simp)
  · obtain ⟨T, hT, ht⟩ := h.exists_subset_card_eq (2 * k)
    have := bound T hT
    omega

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
  have bound := cckp_lemma43_subgraph_encard G hk hC2k C
    (fun {_} he => hC_edges _ he) (fun e he f hf => hC_strong e he f hf _ _) S hS hSC
  have heq : (↑(C.filter fun e => e ∈ S.edgeSet) : Set (Sym2 V)) = S.edgeSet := by
    ext e
    exact Finset.mem_filter.trans (and_iff_right_of_imp (fun h => hSC h))
  rw [← heq, Set.encard_coe_eq_coe_finsetCard] at bound
  exact Nat.cast_le.mp bound

end CCKP43
