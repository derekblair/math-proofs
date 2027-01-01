import MathProofs.DyadicRank.MomentPeelMin
import MathProofs.DyadicRank.MomentDuoBudget

/-! Comparisons that require no symmetry. Closed restriction
never raises a single count. A local count is paid at most once
per middle over both calls. -/
noncomputable section
namespace DyadicRank.MomentPeel
open MomentIsland (part Closed)
open MomentFive (previous records)
open MomentDuo (localMin local_units)
open MomentLocal (reduced)
open Route (Input)
open Sieve.Pinned (Rows)
variable {n p : ℕ}

theorem compare (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :
    units o N M w + Arena.entries N ≤ 2*MomentFive.units o N M w := by
  rw [units]
  split
  next h =>
    have hc := ((both_iff N _).mp h).1
    have ha (b : Bool) :
        min (records (side N b)) (previous o (side N b) (reduced (side N b) M w) p) ≤
        min (records N) (previous o N (reduced N M w) p) :=
      min_le_min (MomentDuo.records_le hc b) (MomentDuo.previous_le o hc b M w)
    have he := MomentIsland.entries N (colour N)
    have hl := ha false
    have hr := ha true
    unfold side at hl hr
    unfold splitCost MomentFive.units
    omega
  · have he := (MomentFive.base o N M w).2
    omega

theorem additive (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :
    units o N M w ≤ 2*(n+1)+Arena.entries N+localMin N M w := by
  rw [units]
  split
  next h =>
    have he := MomentIsland.entries N (colour N)
    have hl := MomentDuo.sum_min ((both_iff N _).mp h).1 M w
    refine (Nat.add_le_add (local_units o (side N false) M w)
      (local_units o (side N true) M w)).trans ?_
    unfold side
    omega
  · exact (local_units o N M w).trans (by omega)

end DyadicRank.MomentPeel
