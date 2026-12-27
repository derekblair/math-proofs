import HasseGridFormula
import HasseDetWords

/-! Split each binary mask at the boundary between column and row
choices. The loop overhead is independent of the payload. -/
namespace HasseCounting.Stack.Minor.Fixed
open Odometer
set_option maxHeartbeats 1200000

private theorem blocks (b k : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range (k*b), f i) =
      ∑ q ∈ Finset.range k, ∑ p ∈ Finset.range b, f (p+b*q) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    apply congrArg (fun x => (∑ q ∈ Finset.range k, ∑ p ∈ Finset.range b, f (p+b*q)) + x)
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.mul_comm k b, Nat.add_comm (b*k)]

private theorem rank_append (u v : List ℕ) :
    rank 2 (u ++ v) = rank 2 u + 2^u.length * rank 2 v := by
  induction u with
  | nil => simp [rank]
  | cons d u ih =>
    rw [List.cons_append, rank, rank, ih, List.length_cons, pow_succ]
    ring

theorem mask_sum (price : List ℕ → ℕ) :
    (∑ i ∈ Finset.range (2^16), price (unrank 2 16 i)) =
      ∑ p ∈ Finset.range 1024, ∑ q ∈ Finset.range 64,
        price (unrank 2 10 p ++ unrank 2 6 q) := by
  rw [show (2:ℕ)^16 = 64*1024 by decide, blocks, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
  have valid : ∀ d ∈ (unrank 2 10 p ++ unrank 2 6 q), d < 2 := by
    intro d hd
    rcases List.mem_append.mp hd with h | h <;> exact unrank_lt (by decide : 0 < 2) _ _ d h
  have eq := unrank_rank valid
  rw [List.length_append, rank_append, length_unrank, length_unrank,
    rank_unrank 2 10 p (Finset.mem_range.mp hp),
    rank_unrank 2 6 q (Finset.mem_range.mp hq)] at eq
  exact congrArg price eq

theorem col_mask {u : List ℕ} (hu : u.length = 10) (v : List ℕ) :
    picks (u ++ v) 0 10 = picks u 0 10 := by
  refine List.filter_congr fun i hi => ?_
  have hi' : i < u.length := by rw [hu]; exact List.mem_range.mp hi
  rw [Nat.zero_add, List.getD_append _ _ _ _ hi']

theorem row_digit {u : List ℕ} (hu : u.length = 10) (v : List ℕ) (i : ℕ) :
    (u ++ v).getD (10+i) 0 = v.getD i 0 := by
  rw [List.getD_append_right _ _ _ _ (by omega), hu, Nat.add_sub_cancel_left]

theorem row_mask {u : List ℕ} (hu : u.length = 10) (v : List ℕ) :
    picks (u ++ v) 10 6 = picks v 0 6 := by
  refine List.filter_congr fun i _ => ?_
  simp only [Nat.zero_add, row_digit hu]

theorem free_mask {u : List ℕ} (hu : u.length = 10) (v : List ℕ) :
    skips (u ++ v) 10 6 = skips v 0 6 := by
  refine List.filter_congr fun i _ => ?_
  simp only [Nat.zero_add, row_digit hu]

/-- For each suffix a leading one costs three. A leading zero
adds eight to the decrement of the suffix, even at wrap. -/
private theorem decrements (n : ℕ) :
    (∑ i ∈ Finset.range (2^n), decrementTicks 2 (unrank 2 n i)) + 7 = 11*2^n := by
  induction n with
  | zero => rw [pow_zero, Finset.sum_range_one] <;> rfl
  | succ n ih =>
    have pair (q : ℕ) :
        (∑ d ∈ Finset.range 2, decrementTicks 2 (unrank 2 (n+1) (d+2*q))) =
          decrementTicks 2 (unrank 2 n q) + 11 := by
      have digit (d : ℕ) (h : d < 2) :
          unrank 2 (n+1) (d+2*q) = d :: unrank 2 n q := by
        rw [unrank, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h,
          Nat.add_mul_div_left _ _ (by decide : 0 < 2), Nat.div_eq_of_lt h, Nat.zero_add]
      rw [Finset.sum_range_succ, Finset.sum_range_one, digit 0 (by decide), digit 1 (by decide)]
      change (borrows (unrank 2 n q)+1)*8 + (if wraps (unrank 2 n q) then 4 else 3) + 3 =
        borrows (unrank 2 n q)*8 + (if wraps (unrank 2 n q) then 4 else 3) + 11
      omega
    rw [pow_succ, blocks]
    simp only [pair, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega

theorem sweep_price (price : List ℕ → ℕ) :
    minorsCharge 6 10 price = 786646 +
      ∑ p ∈ Finset.range 1024, ∑ q ∈ Finset.range 64,
        price (unrank 2 10 p ++ unrank 2 6 q) := by
  have dec := decrements 16
  change (∑ i ∈ Finset.range (2^16), decrementTicks 2 (unrank 2 16 i)) + 7 = 720896 at dec
  rw [minorsCharge, Det.sweep_forward, show (10:ℕ)+6 = 16 by rfl, mask_sum,
    unrank_last (by decide : 0 < 2), length_ulist, List.length_replicate,
    List.sum_replicate, smul_eq_mul]
  rw [show (2:ℕ)^16 = 65536 by decide] at dec ⊢
  omega

end HasseCounting.Stack.Minor.Fixed
