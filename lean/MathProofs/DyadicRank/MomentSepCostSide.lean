import MathProofs.DyadicRank.MomentSepCost
import MathProofs.DyadicRank.MomentJointCount

/-! Sum the exceptional costs only over the separator. The
ordinary vertices pay per distinct incidence on the chosen side. -/
noncomputable section
namespace DyadicRank.MomentSep
open Finset
open Cache.Slots.Deferred.Direct (arcCount arcCount_le)
open MomentDensity (degree)
open MomentDuo (batchSize)
open MomentTrace (rows)
open MomentTwin (Undirected)
open Route (Input)
open Sieve.Pinned (Rows)
variable {n p d : ℕ} {N : Input n} {S : Finset (Fin n)} {f : Fin n → Bool} {b : Bool}

def Light (N : Input n) (S : Finset (Fin n)) (d : ℕ) :=
  ∀ x ∉ S, (rows N (N x).toFinset univ).card ≤ d

def penalty (N : Input n) (S : Finset (Fin n)) := ∑ x ∈ S, 3*(degree N x)^2

theorem penalty_le (N : Input n) (S : Finset (Fin n)) :
    penalty N S ≤ S.card*(3*n^2) := by
  have ht (x : Fin n) : degree N x ≤ n :=
    (card_le_univ _).trans_eq (Fintype.card_fin n)
  have he : penalty N S ≤ ∑ _x ∈ S, 3*n^2 :=
    sum_le_sum fun x _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ht x) _)
  simpa only [sum_const,Nat.nsmul_eq_mul] using he

theorem collect (hu : Undirected N) (hn : ∀ x, x ∉ N x)
    (hl : ∀ x ∉ S, batchSize N x ≤ 3*d*degree N x) :
    MomentFive.records N ≤ 3*d*arcCount N + penalty N S := by
  have h (x : Fin n) :
      batchSize N x ≤ 3*d*degree N x + (if x ∈ S then 3*(degree N x)^2 else 0) := by
    by_cases hx : x ∈ S
    · rw [ite_eq_left hx]
      exact (MomentJoint.exception hu hn x).trans (Nat.le_add_left _ _)
    · rw [ite_eq_right hx,Nat.add_zero]
      exact hl x hx
  change (∑ x, batchSize N x) ≤ 3*d*(∑ x, degree N x) + penalty N S
  refine (sum_le_sum (s := univ) (fun x _ => h x)).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter,penalty]

theorem records (hu : Undirected N) (hn : ∀ x, x ∉ N x) (hl : Light N S d) :
    MomentFive.records N ≤ 3*d*arcCount N + penalty N S :=
  collect hu hn (fun x hx => MomentDensity.local_bound hu hn (hl x hx))

theorem side_budget (h : MomentFive.records (side N S f b) ≤
      3*d*arcCount (side N S f b) + penalty (side N S f b) S)
    (o : Order (Fin n)) (M : ℕ) (w : Rows n p) :
    MomentFive.units o (side N S f b) M w ≤
      n+1+Arena.entries N+(3*d*Arena.entries N+S.card*(3*n^2)) := by
  have he := side_le N S f b
  rw [MomentScout.units_eq]
  refine Nat.add_le_add (Nat.add_le_add_left he _) ?_
  exact (min_le_left _ _).trans (h.trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ ((arcCount_le _).trans he)) (penalty_le _ _)))

theorem side_units (hu : Undirected N) (hn : ∀ x, x ∉ N x)
    (hl : Light (side N S f b) S d) (o : Order (Fin n)) (M : ℕ) (w : Rows n p) :
    MomentFive.units o (side N S f b) M w ≤
      n+1+Arena.entries N+(3*d*Arena.entries N+S.card*(3*n^2)) :=
  side_budget (records (side_symm hu S f b) (side_loopless hn S f b) hl) o M w

end DyadicRank.MomentSep
