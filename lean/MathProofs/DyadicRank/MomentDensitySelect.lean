import MathProofs.DyadicRank.MomentDensityPanel

/-! Discover the two totals once. The trial number, not a rank
parameter, determines the multiplier used by the comparison. -/
noncomputable section
namespace DyadicRank.MomentDensity
open Batch (bits)
open MomentTrial (Stage Runs Bid Colour best loop bill)
open MomentWire (answerBits)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M : ℕ}

def batches (N : Input n) :=
  let T := (MomentTwin.transpose N).1
  let P := MomentFusion.plan N
  fun x =>
    let X := (T x).toFinset
    let Y := (N x).toFinset
    let l := (X.image P.left).card
    let r := (Y.image P.right).card
    l*r + X.card*r + Y.card*l

theorem batches_eq (N : Input n) : batches N = MomentDuo.batchSize N := by
  funext x
  simp only [batches,MomentTicket.incoming_eq,MomentDuo.batchSize,
    MomentTicket.incoming,MomentTicket.outgoing]

def slate (N : Input n) (j : ℕ) := side N (2^j)

theorem agrees (N : Input n) (cost : Colour n → ℕ) {k : ℕ} (hk : k ≤ bits n+1) :
    best cost (choices (MomentLink.name N) (arcs N) (tickets N)) k = best cost (slate N) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [best,best,ih (by omega),choices_eq N (by omega : k ≤ bits n)] <;> rfl

def winner (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :=
  best (MomentTrial.charge o N M w) (slate N) (bits n+1)

def select (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) : Stage (Bid n) :=
  MomentTrial.bind (MomentLink.deliver N) fun g =>
  MomentTrial.bind (panel g (degree N)) fun e =>
  MomentTrial.bind (panel g (batches N)) fun t =>
    loop o N M w (choices g e t) (bits n+1)

def traffic (N : Input n) (M p : ℕ) :=
  6*MomentLink.width n + (7*span n + (7*span n + bill N M p (bits n+1)))

set_option maxHeartbeats 1200000 in
theorem select_spec (o : Order (Fin n)) (N : Input n) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p) :
    Runs (answerBits n M p) (select o N M w) (winner o N M w) (traffic N M p) := by
  unfold select traffic
  rw [batches_eq]
  apply Runs.next (deliver N p hm)
  apply Runs.next (panel_spec (MomentLink.name N) (degree N) hm hp (arcs_lt N))
  apply Runs.next (panel_spec (MomentLink.name N) (MomentDuo.batchSize N) hm hp (records_lt N))
  rw [winner,← agrees N _ (le_refl (bits n+1))]
  exact MomentTrial.loop_spec o N w hm hw hp _ _

end DyadicRank.MomentDensity
