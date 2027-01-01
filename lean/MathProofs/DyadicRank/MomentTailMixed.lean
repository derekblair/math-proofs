import MathProofs.DyadicRank.MomentPinDegree

/-! Cover the two-step walks at each middle vertex by allowing r
walks per incident arc end. Either orientation can be the short one.
Repeated raw entries do not increase the local degrees. -/
noncomputable section
namespace DyadicRank.MomentTail
open Cache.Slots.Deferred.Direct
open Finset Route Sieve.Pinned
variable {n r : ℕ}

def excess (a b r : ℕ) := a*b - (a+b)*r

def mixed (N : Input n) (r : ℕ) :=
  ∑ x, excess ((pinDegrees N).inCount x) ((pinDegrees N).outCount x) r

theorem excess_zero {a b : ℕ} (h : a ≤ r ∨ b ≤ r) : excess a b r = 0 := by
  unfold excess
  apply Nat.sub_eq_zero_of_le
  rcases h with ha | hb
  · rw [Nat.mul_comm a b]
    exact Nat.mul_le_mul (Nat.le_add_left _ _) ha
  · exact Nat.mul_le_mul (Nat.le_add_right _ _) hb

theorem mixed_zero (N : Input n)
    (h : ∀ x, (pinDegrees N).inCount x ≤ r ∨ (pinDegrees N).outCount x ≤ r) :
    mixed N r = 0 :=
  sum_eq_zero fun x _ => excess_zero (h x)

theorem walks_mixed (N : Input n) (r : ℕ) :
    walks N ≤ 2*arcCount N*r + mixed N r := by
  let d := pinDegrees N
  have ho : (∑ x, d.outCount x) = arcCount N := rfl
  have hi : (∑ x, d.inCount x) = arcCount N := arcCount_in N
  have he : (∑ x, (d.inCount x + d.outCount x)*r) = 2*arcCount N*r := by
    rw [← Finset.sum_mul,sum_add_distrib,hi,ho,two_mul]
  rw [← he,mixed,← sum_add_distrib]
  change (∑ x, d.inCount x * d.outCount x) ≤ _
  refine sum_le_sum fun x _ => ?_
  change d.inCount x * d.outCount x ≤ (d.inCount x + d.outCount x)*r +
    excess (d.inCount x) (d.outCount x) r
  unfold excess
  omega

theorem walks_arcs (N : Input n) : walks N ≤ n*arcCount N := by
  rw [arcCount,Finset.mul_sum]
  unfold walks
  refine sum_le_sum fun x _ => Nat.mul_le_mul_right _ ?_
  simpa only [Fintype.card_fin] using card_le_univ (sources N x)

end DyadicRank.MomentTail
