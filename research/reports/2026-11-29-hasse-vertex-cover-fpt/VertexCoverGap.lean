import Mathlib

namespace VertexCoverGap
open Set

/-- A vertex cover of the Hasse graph meets the open interval of any
comparable pair of vertices outside the cover. -/
theorem hasseCover_separator {V : Type*} [PartialOrder V] [Finite V]
    (H : Set V) (hcover : ∀ ⦃u v : V⦄, u ⋖ v → u ∈ H ∨ v ∈ H)
    {a b : V} (ha : a ∉ H) (hb : b ∉ H) (hab : a < b) :
    ∃ c ∈ H, a < c ∧ c < b := by
  obtain ⟨c, hac, hcb⟩ := exists_covBy_le_of_lt hab
  have hc : c ∈ H := (hcover hac).resolve_left ha
  have hne : c ≠ b := by
    intro e
    exact hb (e ▸ hc)
  exact ⟨c, hc, hac.lt, lt_of_le_of_ne hcb hne⟩

/-- All allowed outsider gap assignments already respect every comparison
between outsiders, even when the cover is not a comparability cover. -/
theorem outsiderGap_monotone {V : Type*} [PartialOrder V] [Finite V]
    (H : Set V) (hcover : ∀ ⦃u v : V⦄, u ⋖ v → u ∈ H ∨ v ∈ H)
    (coreRank gap : V → ℕ)
    (lower : ∀ ⦃x c : V⦄, x ∉ H → c ∈ H → c < x → coreRank c ≤ gap x)
    (upper : ∀ ⦃x c : V⦄, x ∉ H → c ∈ H → x < c → gap x < coreRank c)
    {a b : V} (ha : a ∉ H) (hb : b ∉ H) (hab : a < b) :
    gap a < gap b := by
  obtain ⟨c, hc, ha', hb'⟩ := hasseCover_separator H hcover ha hb hab
  exact lt_of_lt_of_le (upper ha hc ha') (lower hb hc hb')

/-- At a generic star-configuration point J, the product of linear forms
outside I vanishes if some member of J lies outside I. -/
theorem diagonalVanishing {K : Type*} [CommMonoidWithZero K]
    {α : Type*} [DecidableEq α] (U I J : Finset α) (hJU : J ⊆ U)
    (f : α → K) (h : ∀ x ∈ J, f x = 0) (hne : ¬ J ⊆ I) :
    ∏ x ∈ U \ I, f x = 0 := by
  classical
  obtain ⟨x, hxJ, hxI⟩ := Finset.not_subset.mp hne
  apply Finset.prod_eq_zero (i := x)
  · simp [hJU hxJ, hxI]
  · exact h x hxJ

theorem diagonalNonzero {K : Type*} [CommMonoidWithZero K] [NoZeroDivisors K]
    [Nontrivial K] {α : Type*} [DecidableEq α] (U I : Finset α)
    (f : α → K) (h : ∀ x ∈ U \ I, f x ≠ 0) :
    (∏ x ∈ U \ I, f x) ≠ 0 := Finset.prod_ne_zero_iff.mpr h

#print axioms hasseCover_separator
#print axioms outsiderGap_monotone
#print axioms diagonalVanishing
#print axioms diagonalNonzero
end VertexCoverGap
