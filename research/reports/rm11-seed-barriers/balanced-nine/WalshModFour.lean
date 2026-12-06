import Lean
namespace WalshModFour
def total (xs : List (Int × Bool)) : Int := (xs.map Prod.fst).sum
def halfSum (xs : List (Int × Bool)) : Int :=
  (xs.map fun (a, bit) => if bit then a else 0).sum
def eval (xs : List (Int × Bool)) : Int :=
  (xs.map fun (a, bit) => if bit then -a else a).sum
theorem difference (xs : List (Int × Bool)) :
    total xs - eval xs = 2 * halfSum xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rcases x with ⟨a, b⟩
    cases b <;> simp [total, eval, halfSum, List.sum_cons] at * <;> omega
theorem divisible_iff (xs : List (Int × Bool)) (ht : total xs % 4 = 0) :
    eval xs % 4 = 0 ↔ halfSum xs % 2 = 0 := by
  have hdiff := difference xs
  omega
end WalshModFour
#print axioms WalshModFour.difference
#print axioms WalshModFour.divisible_iff
