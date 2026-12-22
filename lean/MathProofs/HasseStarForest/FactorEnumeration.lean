import MathProofs.HasseStarForest.FactorGraph

namespace IntervalFactorClique
open Finset
variable {V F : Type} [DecidableEq V] (A : V → Type) [∀ v, Fintype (A v)]
  [∀ v, DecidableEq (A v)] (scope : F → Finset V) (w : (i : F) → Local A scope i → ℕ)

local instance (i : F) : Fintype (Local A scope i) := by unfold Local; infer_instance

/-- Enumerate tuples on just this scope and all their copy indices. -/
def vertices (i : F) : Finset (Pick A scope w i) := univ

def overlapTest (i j : F) (a : Pick A scope w i) (b : Pick A scope w j) : Bool :=
  decide (∀ v : ↥(scope i), ∀ h : v.val ∈ scope j, a.1 v = b.1 ⟨v.val,h⟩)

omit [∀ v, Fintype (A v)] in
theorem matches_iff (i j : F) (a : Pick A scope w i) (b : Pick A scope w j) :
    overlapTest A scope w i j a b = true ↔ agree A scope w i j a b := by
  rw [overlapTest, decide_eq_true_eq]
  exact ⟨fun h v hi => h ⟨v,hi⟩, fun h v => h _ v.property⟩

def edges (i j : F) : Finset (Pick A scope w i × Pick A scope w j) :=
  ((vertices A scope w i) ×ˢ (vertices A scope w j)).filter
    fun ab => overlapTest A scope w i j ab.1 ab.2

omit [∀ v, DecidableEq (A v)] in
theorem vertices_all (i : F) (a : Pick A scope w i) : a ∈ vertices A scope w i :=
  mem_univ _

theorem edges_eq [Fintype F] {k : ℕ} (e : F ≃ Fin k) (i j : Fin k) :
    edges A scope w (e.symm i) (e.symm j) = (graph A scope w e).edgeSet i j := by
  classical
  ext ab
  simp only [edges, mem_filter, mem_product, vertices_all, true_and, matches_iff]
  simp only [graph, mem_filter, mem_univ, true_and]

omit [∀ v, DecidableEq (A v)] in
theorem candidate_pairs [Fintype F] {n p : ℕ} [NeZero p]
    (z : (i : F) → Local A scope i → ZMod p)
    (domains : ∀ v, Fintype.card (A v) ≤ n + 1)
    (arity : ∀ i, (scope i).card ≤ 3) :
    let U := vertices A scope (copies A scope z)
    (∑ i, ∑ j, ((U i) ×ˢ (U j)).card) ≤
      (Fintype.card F * ((n+1)^3 * (p-1)))^2 := by
  intro U
  have h := vertex_bound A scope z domains arity
  unfold Vertices at h
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma] at h
  simp only [card_product, ← Finset.mul_sum, ← Finset.sum_mul, pow_two]
  have h' : (∑ i, (U i).card) ≤ Fintype.card F * ((n+1)^3 * (p-1)) := by
    simpa only [U, vertices, card_univ, Pick] using h
  exact Nat.mul_le_mul h' h'

end IntervalFactorClique
