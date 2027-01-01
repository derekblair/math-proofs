import MathProofs.DyadicRank.MomentDuoAdd

/-! On every input the new coefficient is at most one extra
row allowance over either of the original two local counts. -/
noncomputable section
namespace DyadicRank.MomentDuo
open MomentIsland (part Closed side test closed_reduced filtered)
open MomentFive (records)
open MomentLocal (reduced)
open Route (Input)
open Sieve.Pinned (Rows walks)
variable {n p : ℕ}

def localMin (N : Input n) (M : ℕ) (w : Rows n p) :=
  min (records N) (walks (reduced N M w))

theorem local_units (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :
    MomentFive.units o N M w ≤ n+1+Arena.entries N+localMin N M w := by
  unfold MomentFive.units MomentFive.previous MomentChoice.jobs localMin
  refine Nat.add_le_add_left (le_min (min_le_left _ _) ?_) _
  exact (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))

theorem sum_min {N : Input n} {f : Fin n → Bool} (hc : Closed N f) (M : ℕ) (w : Rows n p) :
    localMin (part N f false) M w + localMin (part N f true) M w ≤ localMin N M w := by
  unfold localMin
  rw [filtered hc false,filtered hc true]
  exact le_min ((Nat.add_le_add (min_le_left _ _) (min_le_left _ _)).trans (records_sum hc))
    ((Nat.add_le_add (min_le_right _ _) (min_le_right _ _)).trans_eq
      (walks_sum (closed_reduced hc M w)))

theorem additive (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :
    units o N M w ≤ 2*(n+1)+Arena.entries N+localMin N M w := by
  rw [units]
  split
  next h =>
    have he := MomentIsland.entries N (side o)
    have hl := sum_min ((MomentIsland.test_iff _ _).mp h) M w
    refine (Nat.add_le_add (local_units o (half o N false) M w)
      (local_units o (half o N true) M w)).trans ?_
    unfold half
    omega
  · exact (local_units o N M w).trans (by omega)

end DyadicRank.MomentDuo
