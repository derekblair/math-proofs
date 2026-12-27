import HasseEdgeBits
import HasseEdgeFloors

/-! Sum popcounts over a nonnegative arithmetic progression. Each bit
of weight 2^j contributes 2^j - 1 to the sum of the quotients by all
positive powers of two. -/
namespace HasseCounting.Stack.Minor.Affine
open HasseVertexCoverFPT
set_option maxHeartbeats 1600000

private theorem half (x : ℕ) :
    ones x = x%2 + ones (x/2) := by
  have bit : ones (x%2) = x%2 := by
    rcases Nat.mod_two_eq_zero_or_one x with h|h
    · simp [h, ones, encodeCount]
    · rw [h, one_bit]
  simpa only [pow_one, bit] using split_bits x 1

private theorem binary (w x : ℕ) (fit : x < 2^w) :
    ones x + (∑ j ∈ Finset.range w, x/2^(j+1)) = x ∧ ones x ≤ w := by
  induction w generalizing x with
  | zero =>
    rw [pow_zero] at fit
    simp [show x = 0 by omega, ones, encodeCount]
  | succ w ih =>
    rw [pow_succ] at fit
    have prev := ih (x/2) (by omega)
    have shift (j : ℕ) : x/2^(j+1+1) = x/2/2^(j+1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ' 2 (j+1)]
    rw [Finset.sum_range_succ', half]
    simp only [shift, Nat.zero_add, pow_one]
    omega

theorem ones_upper {x w : ℕ} (h : x < 2^w) : ones x ≤ w :=
  (binary w x h).2

def bitSum (n a b : ℕ) :=
  progression n a b - ((List.range 52).map fun j => fast 80 n (2^(j+1)) a b).sum

theorem bitSum_eq {n a b : ℕ} (fit : a*n+b < 2^52) :
    bitSum n a b = ∑ i ∈ Finset.range n, ones (a*i+b) := by
  have exactSum : (∑ i ∈ Finset.range n, ones (a*i+b)) +
      (∑ j ∈ Finset.range 52, fast 80 n (2^(j+1)) a b) = progression n a b := by
    have atBit (j : ℕ) : fast 80 n (2^(j+1)) a b = floors n (2^(j+1)) a b :=
      fast_eq _ _ _ _ _ (by positivity)
    simp only [atBit, floors]
    rw [Finset.sum_comm,
      ← Finset.sum_add_distrib, ← progression_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact (binary 52 _ (lt_of_le_of_lt
      (Nat.add_le_add_right (Nat.mul_le_mul_left a (Finset.mem_range.mp hi).le) b) fit)).1
  rw [bitSum, sum_range_list]
  omega

theorem negative_sum {n a b : ℕ} (fit : a*n+b < 2^52) :
    n*321 - bitSum n a b = ∑ i ∈ Finset.range n, (321 - ones (a*i+b)) := by
  have h : (∑ i ∈ Finset.range n, (321 - ones (a*i+b))) +
      (∑ i ∈ Finset.range n, ones (a*i+b)) = ∑ _i ∈ Finset.range n, (321:ℕ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have le := (binary 52 _ (lt_of_le_of_lt
      (Nat.add_le_add_right (Nat.mul_le_mul_left a (Finset.mem_range.mp hi).le) b) fit)).2
    omega
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h
  rw [bitSum_eq fit]
  omega

end HasseCounting.Stack.Minor.Affine
