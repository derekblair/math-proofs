import MathProofs.DyadicRank.MomentLinkRun
import MathProofs.DyadicRank.MomentScatterRun
import MathProofs.DyadicRank.MomentDuoAdd
import MathProofs.DyadicRank.MomentTrialLoop

/-! Components pay for their tickets from their own distinct
arcs. A high-degree vertex need not pass any individual test. -/
noncomputable section
namespace DyadicRank.MomentDensity
open Batch (bits)
open Cache.Slots.Deferred.Direct (arcCount)
open MomentDuo (batchSize)
open MomentIsland (Closed part)
open MomentLink (name)
open MomentScatter (total)
open MomentTrial (Colour width)
open Route (Input)
variable {n : ℕ} {N : Input n} {f : Colour n} {d : ℕ}

def degree (N : Input n) (x : Fin n) := (N x).toFinset.card

def tickets (N : Input n) := total (name N) (batchSize N)
def arcs (N : Input n) := total (name N) (degree N)

def cutOff (N : Input n) (d : ℕ) (i : Fin n) :=
  decide (3*d*arcs N i < tickets N i)

def side (N : Input n) (d : ℕ) (x : Fin n) := cutOff N d (name N x)

def Eligible (N : Input n) (d : ℕ) (f : Colour n) :=
  Closed N f ∧ ∀ i, f i = false → tickets N i ≤ 3*d*arcs N i

theorem closed (N : Input n) (d : ℕ) : Closed N (side N d) :=
  fun x y hy => congrArg (cutOff N d) (MomentLink.edge N x y hy)

theorem side_iff (N : Input n) (d : ℕ) (x : Fin n) :
    side N d x = true ↔ 3*d*arcs N (name N x) < tickets N (name N x) :=
  decide_eq_true_iff

theorem contains (hf : Eligible N d f) (x : Fin n) (hx : side N d x = true) :
    f x = true := by
  cases he : f x with
  | false =>
    have ht := hf.2 _ ((MomentLink.respects hf.1 x).trans he)
    exact (not_lt.mpr ht ((side_iff N d x).mp hx)).elim
  | true => rfl

theorem decreasing {c : ℕ} (h : c ≤ d) (x : Fin n) (hx : side N d x = true) :
    side N c x = true :=
  (side_iff N c x).mpr (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 h))
    ((side_iff N d x).mp hx))

theorem order_bound (N : Input n) : arcCount N ≤ n*n :=
  (MomentTail.by_degree N (d := n)
    (fun x => by simpa only [Fintype.card_fin] using Finset.card_le_univ (N x).toFinset)).2

theorem arcs_lt (N : Input n) : arcCount N < 2^width n := by
  refine (Batch.lt_two_pow _).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) ?_)
  exact ((Batch.bits_mono (order_bound N)).trans (Batch.bits_mul n n)).trans
    (by unfold width MomentTicket.width; omega)

theorem records_lt (N : Input n) : MomentFive.records N < 2^width n :=
  (Batch.lt_two_pow _).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
    (MomentTicket.digits (MomentFusion.plan N) N))

end DyadicRank.MomentDensity
