import MathProofs.DyadicRank.MomentJointCount
import MathProofs.DyadicRank.MomentDensityRank

/-! The two padded calls pay their combined input length once.
Their scores can be bounded by different methods. -/
noncomputable section
namespace DyadicRank.MomentJoint
open Cache.Slots.Deferred.Direct (arcCount)
open MomentDensity (degree)
open MomentScout (score)
open MomentShelter (factor)
open MomentTwin (Undirected)
open Route (Input)
open Sieve.Pinned (Rows)
variable {n p M d a t l : ℕ} {N : Input n} {u : Fin n} {f : Fin n → Bool}
  {o : Order (Fin n)} {w : Rows n p}

def units (o : Order (Fin n)) (N : Input n) (u : Fin n) (f : Fin n → Bool)
    (M : ℕ) (w : Rows n p) :=
  MomentFive.units o (part N u f false) M w + MomentFive.units o (part N u f true) M w

theorem split (ha : MomentFive.records (part N u f false) ≤ a)
    (ht : score o (part N u f true) M w ≤ t) :
    units o N u f M w ≤ 2*(n+1)+Arena.entries N + a + t := by
  have he := entries N u f
  have hx : score o (part N u f false) M w ≤ a := (min_le_left _ _).trans ha
  simp only [units,MomentScout.units_eq]
  omega

theorem estimate (hc : Closed N u f) (hu : Undirected N) (hn : ∀ x, x ∉ N x)
    (hl : Light (part N u f false) u d) (ht : score o (part N u f true) M w ≤ t) :
    units o N u f M w ≤ 2*(n+1)+Arena.entries N +
      (3*d*arcCount (part N u f false) + 3*(degree (part N u f false) u)^2) + t :=
  split (records (undirected hc hu false) (loopless hn u f false) hl) ht

theorem right_rank (o : Order (Fin n)) (M : ℕ) (w : Rows n p)
    (hs : bounded (Sparse.host N) l (depth o) o.vertices) :
    score o N M w ≤ 2^depth o * factor (2^l-1) p :=
  (MomentDensity.roof o N M w).trans (MomentShelter.root_rank o M w hs)

theorem two_sides (hc : Closed N u f) (hu : Undirected N) (hn : ∀ x, x ∉ N x)
    (hl : Light (part N u f false) u d)
    (hs : bounded (Sparse.host (part N u f true)) l (depth o) o.vertices)
    (M : ℕ) (w : Rows n p) :
    units o N u f M w ≤ 2*(n+1)+Arena.entries N +
      (3*d*Arena.entries N + 3*n^2) + 2^depth o * factor (2^l-1) p :=
  split (first hc hu hn hl) (right_rank o M w hs)

end DyadicRank.MomentJoint
