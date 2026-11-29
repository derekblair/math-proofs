import Mathlib.Tactic

/-! Exact finite transitivity of the strong majority used in the pruning.
A/B/C can be the sets of extensions placing x before y, y before z,
and x before z. Transitivity in each extension gives the intersection premise. -/

namespace StrongMajority

variable {Ω : Type*} [DecidableEq Ω]

theorem finite_union_bound {U A B C : Finset Ω} (ha : A ⊆ U) (hb : B ⊆ U)
    (htrans : A ∩ B ⊆ C) : A.card + B.card ≤ U.card + C.card := by
  have h₁ := Finset.card_le_card (Finset.union_subset ha hb)
  have h₂ := Finset.card_le_card htrans
  have h₃ := Finset.card_union_add_card_inter A B
  omega

theorem strict_transitive {U A B C : Finset Ω} (ha : A ⊆ U) (hb : B ⊆ U)
    (htrans : A ∩ B ⊆ C) (hAB : 2*U.card < 3*A.card)
    (hBC : 2*U.card < 3*B.card)
    (hgap : 3*C.card < U.card ∨ 2*U.card < 3*C.card) :
    2*U.card < 3*C.card := by
  have h := finite_union_bound ha hb htrans
  omega

theorem closedRelaxationOfCounts {N a b c d e f : ℕ}
    (hn : a+b+c+d+e+f=N)
    (hab : 2*N < 3*(a+b+e))
    (hac : 2*N < 3*(a+b+c))
    (hbc : 2*N < 3*(a+c+d)) :
    3*(c+d+f) ≤ N ∧ 3*(d+e+f) ≤ N ∧ 3*(b+e+f) ≤ N := by
  omega

#print axioms finite_union_bound
#print axioms strict_transitive
#print axioms closedRelaxationOfCounts

end StrongMajority
