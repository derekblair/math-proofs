import MathProofs.DyadicRank.MomentPruneCounts
import MathProofs.DyadicRank.MomentTailCharge

/-! Pool against the original raw length, even after many arcs
are discarded. This makes the residual monotone under pruning. -/
noncomputable section
namespace DyadicRank.MomentPrune
open Batch (bits)
open MomentTail
open Route Sieve.Pinned
variable {n p r : ℕ}

def residual (s : Masks n) (N : Input n) (r p : ℕ) :=
  walks (prune s N) - window n (Arena.entries N) r p

theorem residual_le (s : Masks n) (N : Input n) (hn : ∀ x, x ∉ N x) (r p : ℕ) :
    residual s N r p ≤ min (overrun N r p) (envelope s - window n (Arena.entries N) r p) :=
  le_min (Nat.sub_le_sub_right (walks_le s N) _)
    (Nat.sub_le_sub_right (walks_envelope s N hn) _)

theorem pruned_charge (s : Masks n) (N : Input n) (M : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    MomentTail.charge (prune s N) M p ≤ rankPrice n (Arena.entries N) (bits n) (bits M) r p +
      residual s N r p * walkPrice (bits n) (bits M) p := by
  have hb : basePrice n (Arena.entries (prune s N)) (bits n) (bits M) p ≤
      basePrice n (Arena.entries N) (bits n) (bits M) p := by
    rw [base_rows,base_rows]
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ (entries_le s N)) _) _
  have hw : walks (prune s N) ≤ window n (Arena.entries N) r p + residual s N r p := by
    unfold residual
    omega
  exact (charge_bound (prune s N) M (by omega : 0 < p)).trans
    ((Nat.add_le_add_right hb _).trans (rank_bound _ _ _ _ hr hp hw))

end DyadicRank.MomentPrune
