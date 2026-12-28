import MathProofs.DyadicRank.MomentFivePlan

/-! Return the winning count without invoking the winner. The
filtered walk count bounds the returned word, independently of
the raw list lengths and the number of parallel paths. -/
noncomputable section
namespace DyadicRank.MomentScout
open Batch (bits)
open MomentLocal (reduced)
open Route (Input)
open Sieve.Pinned (Rows walks)
variable {n p : ℕ}

def score (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :=
  min (MomentFive.records N) (MomentFive.previous o N (reduced N M w) p)

theorem units_eq (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :
    MomentFive.units o N M w = n+1+Arena.entries N+score o N M w := rfl

theorem walks_le (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :
    score o N M w ≤ walks (reduced N M w) := by
  unfold score MomentFive.previous MomentChoice.jobs
  exact (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))

theorem score_le (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :
    score o N M w ≤ n^3 :=
  (walks_le o N M w).trans ((MomentChoice.walks_bound _).trans_eq (by ring))

theorem digits (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :
    bits (score o N M w) ≤ 3*bits n :=
  (Batch.bits_mono (walks_le o N M w)).trans (MomentChoice.walks_digits _)

/-- The argument v is the value sampled at the root of the postorder pass. -/
def minimum (N G : Input n) (v : ℕ) :=
  min (MomentTicket.meter (MomentFusion.plan N) N).val
    (min (MomentTwin.discover G).1.volume (min (MomentFusion.labels N).1.volume v))

theorem minimum_eq (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :
    minimum N (reduced N M w) (MomentFusion.score o (reduced N M w) p) = score o N M w := by
  rw [minimum,MomentTicket.meter_eq,MomentFusion.score_eq,score,MomentFive.records,
    MomentFive.previous,MomentRediscover.volume,MomentFusion.volume] <;> rfl

end DyadicRank.MomentScout
