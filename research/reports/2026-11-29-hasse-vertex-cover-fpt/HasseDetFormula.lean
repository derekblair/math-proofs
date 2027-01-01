import HasseDetCharges
import HasseDetWords
import HasseDetPermutations

/-! An arithmetic expression for the exact determinant time at any
positive order. Only the machine itself enumerates the m^m tuples. -/
namespace HasseCounting.Stack.Det
open Odometer
set_option maxHeartbeats 1200000

def borrowSum (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => borrowSum b n + b^n

private theorem borrow_sum (b n : ℕ) :
    (∑ i ∈ Finset.range n, b^i) = borrowSum b n := by
  induction n with
  | zero => simp [borrowSum]
  | succ n ih => rw [Finset.sum_range_succ, ih, borrowSum]

def acceptedPrice (m W : ℕ) :=
  m.factorial * (termFixed m W + (7*m.choose 2 + 14*m)) +
    (m.factorial * (33*m.choose 3 + (63+6*W)*m.choose 2)) / 2

theorem accepted_price (m W : ℕ) :
    (∑ i ∈ Finset.range (m^m), if violations never [] (unrank m m i) = 0
      then termTicks m W (unrank m m i) else 0) = acceptedPrice m W := by
  have single (σ : Equiv.Perm (Fin m)) :
      singles m digitFee (List.ofFn fun i => (σ i : ℕ)) = 7*m.choose 2 + 14*m := by
    simp only [singles, getD_ofFn]
    rw [Equiv.sum_comp σ (fun i => digitFee i.val), Fin.sum_univ_eq_sum_range digitFee,
      digit_total]
  rw [accepted_sum m (termTicks m W)]
  simp only [term_charges, single]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, smul_eq_mul, permutation_pairs, sign_total, acceptedPrice]

def filterPrice (m : ℕ) :=
  m^m * (4 + (7*m.choose 2 + 14*m)) +
    m.choose 2 * m^(m-2) * (27*m.choose 3 + 53*m.choose 2 + 20*m)

private theorem ordered_price {m : ℕ} (hm : 0 < m) (W : ℕ) :
    (∑ i ∈ Finset.range (m^m), orderedTicks never (fun _ _ => 1) (unrank m m i)
      (termTicks m W (unrank m m i))) = filterPrice m + acceptedPrice m W := by
  have charge (i : ℕ) := ordered_charges (length_unrank m m i) (termTicks m W (unrank m m i))
  simp only [charge, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [words_singles hm, words_doubles hm, accepted_price, digit_total, filter_total,
    filterPrice, Nat.mul_add (m^m) 4]

/-- W excludes the sign bit, as in detTicks. The control charge counts
the wrap flag and final loop exit separately from the four per tuple. -/
def detFormula (m W : ℕ) :=
  (3*(W+1)+2) + (2*m+2) + 1 + (2*m+2+(m*(2*(m-1)+4)+1)) +
    (filterPrice m + acceptedPrice m W + 4*m^m + (2*m+4)*borrowSum m m + 2) +
    (m*m+1) + m

theorem det_formula {m : ℕ} (hm : 0 < m) (W : ℕ) : detTicks m W = detFormula m W := by
  rw [detTicks, orderSweepTicks, sweep_forward, ordered_price hm, words_decrement hm,
    borrow_sum, detFormula]
  omega

end HasseCounting.Stack.Det
