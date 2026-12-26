import Std
namespace DenseAffineCube
def Good (d x : Int) : Prop := x = 0 ∨ x = d

theorem cannot_all_four (d c a b : Int) (hd : 0 < d)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬ (Good d c ∧ Good d (c+a) ∧ Good d (c+b) ∧ Good d (c+a+b)) := by
  intro h
  rcases h with ⟨h0,h1,h2,h3⟩
  unfold Good at h0 h1 h2 h3
  rcases h0 with z|z <;> rcases h1 with x|x <;>
    rcases h2 with y|y <;> rcases h3 with w|w <;> omega

-- Each valid unary predicate restricts only its own bit.
def allowed (d c a : Int) : Nat :=
  (if c == 0 || c == d then 1 else 0) +
  (if c+a == 0 || c+a == d then 1 else 0)

theorem unary_bound (d c a : Int) : allowed d c a ≤ 2 := by
  unfold allowed
  split <;> split <;> decide

#print axioms cannot_all_four
#print axioms unary_bound
end DenseAffineCube
