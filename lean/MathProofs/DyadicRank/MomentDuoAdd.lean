import MathProofs.DyadicRank.MomentDuoCompare

/-! A middle has outgoing neighbours in at most one of the
two calls. This avoids a factor of two for an incident-record
or walk certificate. A directed input is sufficient. -/
noncomputable section
namespace DyadicRank.MomentDuo
open Finset
open MomentIsland (part Closed sources_part)
open MomentTicket (incoming)
open MomentFusion (plan)
open Route (Input)
open Sieve.Pinned (sources walks)
variable {n : ℕ} {N : Input n} {f : Fin n → Bool}

def batchSize (N : Input n) (a : Fin n) :=
  let P := plan N
  (incoming P N a).card*(MomentTicket.outgoing P N a).card +
    (sources N a).card*(MomentTicket.outgoing P N a).card + (N a).toFinset.card*(incoming P N a).card

theorem batch_le (hc : Closed N f) (b : Bool) (a : Fin n) :
    batchSize (part N f b) a ≤ if f a = b then batchSize N a else 0 := by
  by_cases h : f a = b
  · rw [ite_eq_left h]
    obtain ⟨hl,hr⟩ := local_counts hc b a
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hl hr)
      (Nat.mul_le_mul (card_le_card (sources_le N f b a)) hr))
      (Nat.mul_le_mul (card_le_card (targets_le N f b a)) hl)
  · have he : part N f b a = [] := by rw [part,ite_eq_right h]
    simp [batchSize,MomentTicket.outgoing,he]

theorem records_sum (hc : Closed N f) :
    MomentFive.records (part N f false) + MomentFive.records (part N f true) ≤
      MomentFive.records N := by
  change (∑ a, batchSize (part N f false) a) + (∑ a, batchSize (part N f true) a) ≤
    ∑ a, batchSize N a
  rw [← sum_add_distrib]
  refine sum_le_sum fun a _ => (Nat.add_le_add (batch_le hc false a) (batch_le hc true a)).trans ?_
  cases f a <;> simp

theorem walks_sum (hc : Closed N f) :
    walks (part N f false) + walks (part N f true) = walks N := by
  unfold walks
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  cases h : f a with
  | false =>
    rw [sources_part hc h]
    simp [part,h]
  | true =>
    rw [sources_part hc h]
    simp [part,h]

end DyadicRank.MomentDuo
