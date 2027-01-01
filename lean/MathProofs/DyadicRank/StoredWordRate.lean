import MathProofs.DyadicRank.StoredWordUpdate

/-! Relate the measured arithmetic columns to the old schedule.
Zero tests may stop early. The bound permits a full search. -/
namespace DyadicRank.StoredWord
open Bits (productCost macCost)
open WordSieve (addCost)

def rate (b : ℕ) := 2*b*productCost b + macCost b

theorem mac_le (b : ℕ) : macCost b ≤ rate b := Nat.le_add_left _ _

theorem add_le (b : ℕ) : addCost b ≤ rate b :=
  (Nat.le_add_left (addCost b) (productCost b)).trans (mac_le b)

theorem column_le (b d h t : ℕ) (ht : t ≤ b*d) :
    d*(h*addCost b)+t ≤ (2*d+d*h)*rate b := by
  have hb : b ≤ rate b := le_trans (by unfold addCost; omega) (add_le b)
  refine (Nat.add_le_add (Nat.mul_le_mul_left d (Nat.mul_le_mul_left h (add_le b)))
    (ht.trans (Nat.mul_le_mul_right _ hb))).trans ?_
  rw [add_mul,← mul_assoc,mul_comm (rate b) d]
  rw [add_comm (d*h*rate b)]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega : d ≤ 2*d)) _

theorem success_le (b d : ℕ) (hd : 1 ≤ d) : success b d ≤ (d+2*d^2)*rate b := by
  have hp : productCost b ≤ rate b :=
    (Nat.le_add_right _ (2*(b+1))).trans (mac_le b)
  have hi : 2*b*productCost b ≤ d^2*rate b :=
    (Nat.le_add_right _ (macCost b)).trans (Nat.le_mul_of_pos_left _ (by positivity))
  refine (Nat.add_le_add (Nat.add_le_add hi (Nat.mul_le_mul_left d hp))
    (Nat.mul_le_mul_left d (Nat.mul_le_mul_left d (mac_le b)))).trans_eq ?_
  ring

end DyadicRank.StoredWord
