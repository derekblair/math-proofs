import Mathlib.Tactic

namespace VertexIntegritySignedShuffle

theorem distinct_neighbor_degree_bound (L c endpoint : ℕ)
    (hc : c ≤ L) (hL : 1 ≤ L) (hEnd : endpoint ≤ 2*c)
    (hd : 2*c-endpoint ≤ 2*(L-1)) :
    (2*c-endpoint ≤ 2*(L-1)-(2*c-endpoint)) ↔
      c+1 ≤ (L-c)+endpoint := by omega

theorem large_gap (L b c endpoint : ℕ) (h : 2*b+1 ≤ L) (hc : c ≤ b) :
    c+1 ≤ (L-c)+endpoint := by omega

variable {E : Type*}

theorem omitted_positive_improves (score : E → ℤ) {S T : Finset E}
    (hST : S ⊆ T) {x : E} (hxt : x∈T) (hxs : x∉S) (hp : 0<score x)
    (safe : ∀ y ∈ T, y ∉ S → 0≤score y) :
    ∑ x ∈ S, score x < ∑ x ∈ T, score x :=
  Finset.sum_lt_sum_of_subset hST hxt hxs hp safe

#print axioms distinct_neighbor_degree_bound
#print axioms large_gap
#print axioms omitted_positive_improves
end VertexIntegritySignedShuffle
