import Mathlib

namespace TypedGirthSwitch

/-- When every new short cycle injects into a displaced old short cycle
and the selected old bad cycle is missed, the affected count decreases. -/
theorem affected_decreases {New Old : Type*} [Fintype New] [Fintype Old]
    (f : New → Old) (inject : Function.Injective f) (q : Old)
    (miss : ∀ x, f x ≠ q) : Fintype.card New < Fintype.card Old := by
  exact Fintype.card_lt_of_injective_of_notMem f inject (by
    rintro ⟨x,hx⟩
    exact miss x hx)

theorem two_disjoint_new_edges {l a b : ℕ} (hl : 2 ≤ l)
    (ha : l-1 ≤ a) (hb : l-1 ≤ b) : l < 2+a+b := by omega

theorem four_new_edges {l a b : ℕ} (hl : 2 ≤ l)
    (ha : l-2 ≤ a) (hb : l-2 ≤ b) : l < 4+a+b := by omega

theorem unsplit_old_path {l a b : ℕ} (hshort : a+b+2 ≤ l)
    (ha : 0 < a) (hb : 0 < b) : a+1 < l ∧ b+1 < l := by omega

#print axioms affected_decreases
#print axioms two_disjoint_new_edges
#print axioms four_new_edges
#print axioms unsplit_old_path
end TypedGirthSwitch
