import Lean
namespace CenteredShell
theorem max_gain {I : Type} (a b : I → Int) (u v t : Int)
  (dom : ∀ j, b j - a j ≤ t) (prev : ∀ j, a j ≤ u)
  (attains : ∃ j, b j = v) : v-u ≤ t := by
  rcases attains with ⟨j, hj⟩
  have h := dom j
  have p := prev j
  omega
theorem min_gain {I : Type} (a b : I → Int) (u v t : Int)
  (dom : ∀ j, b j-a j ≤ t) (next : ∀ j, v ≤ b j)
  (attains : ∃ j, a j = u) : v-u ≤ t := by
  rcases attains with ⟨j, hj⟩
  have h := dom j
  have p := next j
  omega
theorem abs_change_bound (a b s : Int) (hs : 0 ≤ s) (h : b-a ≤ s) :
  (if 0 ≤ b-a then b-a else a-b) ≤ 2*s + a-b := by
  split <;> omega
#print axioms max_gain
#print axioms min_gain
#print axioms abs_change_bound
end CenteredShell
