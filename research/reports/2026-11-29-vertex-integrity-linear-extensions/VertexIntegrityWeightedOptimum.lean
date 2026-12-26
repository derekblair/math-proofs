import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A globally maximal feasible subset of positive bumps exhausts the
positive bump set of every linear extension that realizes it. -/

namespace VertexIntegrityWeightedOptimum

variable {E Order : Type*} [DecidableEq E]

def score (w : E → ℕ) (S : Finset E) : ℕ := ∑ x ∈ S, w x

theorem saturated_of_max (w : E → ℕ) {S B : Finset E}
    (hsub : S ⊆ B) (hpos : ∀ x ∈ B, 0 < w x)
    (hmax : score w B ≤ score w S) : S = B := by
  apply Finset.Subset.antisymm hsub
  intro x hx
  by_contra hn
  have h : score w S < score w B :=
    Finset.sum_lt_sum_of_subset hsub hx hn (hpos x hx) (fun y _ _ => Nat.zero_le (w y))
  exact (Nat.not_lt_of_ge hmax) h

theorem existsUnique_realized_optimal_subset (w : E → ℕ)
    (bump : Order → Finset E) (o : Order)
    (hpos : ∀ e ∈ bump o, 0 < w e) :
    ∃! S : Finset E, S ⊆ bump o ∧ score w (bump o) ≤ score w S := by
  refine ⟨bump o, ⟨fun _ h => h, le_rfl⟩, ?_⟩
  intro S h
  exact saturated_of_max w h.1 hpos h.2

end VertexIntegrityWeightedOptimum
