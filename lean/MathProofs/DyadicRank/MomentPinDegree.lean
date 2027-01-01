import MathProofs.DyadicRank.MomentPinRates
import MathProofs.DyadicRank.WalkRows

/-! Count distinct directed arcs. A repeated raw entry never creates
an additional image. The two endpoint tests use opposite directions. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Finset Route Sieve.Pinned
variable {n : ℕ}

structure PinDegrees (n : ℕ) where
  outCount : Fin n → ℕ
  inCount : Fin n → ℕ

def pinDegrees (N : Input n) : PinDegrees n :=
  ⟨fun x => (N x).toFinset.card,fun y => (sources N y).card⟩

def arcCount (N : Input n) := ∑ x, (N x).toFinset.card

theorem arcCount_le (N : Input n) : arcCount N ≤ Arena.entries N :=
  sum_le_sum fun x _ => (N x).toFinset_card_le

theorem arcCount_in (N : Input n) : (∑ y, (pinDegrees N).inCount y) = arcCount N := by
  simp only [pinDegrees,sources,card_filter,arcCount]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have h : (univ.filter fun y => y ∈ N x) = (N x).toFinset := by ext; simp
  rw [← card_filter,h]

def aboveCount (d : Fin n → ℕ) (k : ℕ) := univ.filter fun x => k ≤ d x

theorem aboveCount_le {d : Fin n → ℕ} {k e : ℕ} (hk : 0 < k) (he : ∑ x, d x ≤ e) :
    (aboveCount d k).card ≤ min n (e/k) := by
  refine le_min (by simpa only [Fintype.card_fin] using card_le_univ (aboveCount d k))
    ((Nat.le_div_iff_mul_le hk).mpr ?_)
  calc
    _ = ∑ _x ∈ aboveCount d k, k := by rw [sum_const,Nat.nsmul_eq_mul]
    _ ≤ ∑ x ∈ aboveCount d k, d x := sum_le_sum fun _ h => (mem_filter.mp h).2
    _ ≤ ∑ x, d x := sum_le_sum_of_subset (subset_univ _)
    _ ≤ e := he

end DyadicRank.Cache.Slots.Deferred.Direct
