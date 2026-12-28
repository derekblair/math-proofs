import MathProofs.DyadicRank.MomentShelterMass
import MathProofs.DyadicRank.MomentFivePlan

/-! The keyed count bounds a five-way run regardless of the winner.
These estimates require no hypotheses on extensions of traces. -/
noncomputable section
namespace DyadicRank.MomentShelter
open MomentLocal (reduced root)
open MomentTrace (Width degree)
open MomentFive (units previous)
open Route (Input)
open Sieve.Pinned (Rows)
variable {n q d p : ℕ} {N : Input n}

theorem units_root (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :
    units o N M w ≤ n+1+Arena.entries N + root o (reduced N M w) p := by
  unfold units previous MomentChoice.jobs
  exact Nat.add_le_add_left ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))) _

theorem units_width (o : Order (Fin n)) (M : ℕ) (w : Rows n p)
    (h : Width N q (depth o) o.vertices) :
    units o N M w ≤ n+1+Arena.entries N + 2^depth o * factor q p :=
  (units_root o N M w).trans (Nat.add_le_add_left (root_active o M w (of_width h)) _)

theorem units_rank (o : Order (Fin n)) (M : ℕ) (w : Rows n p)
    (h : bounded (Sparse.host N) d (depth o) o.vertices) :
    units o N M w ≤ n+1+Arena.entries N + 2^depth o * factor (2^d-1) p :=
  (units_root o N M w).trans (Nat.add_le_add_left (root_rank o M w h) _)

theorem units_unchanged (o : Order (Fin n)) (M : ℕ) (w : Rows n p)
    (h : bounded (Sparse.host N) d (depth o) o.vertices) (he : reduced N M w = N) :
    units o N M w ≤ n+1+Arena.entries N + 2^depth o * (2*(2^d-1)+1)^degree (2+p) := by
  refine (units_root o N M w).trans ?_
  rw [he]
  exact Nat.add_le_add_left (original o p h) _

end DyadicRank.MomentShelter
