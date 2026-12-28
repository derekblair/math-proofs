import MathProofs.DyadicRank.MomentTailWindow

/-! Pool unused allowances across different middle vertices.
The remaining walk count is bounded both by the mixed tail and
by the excess of distinct arcs over the rank factor. -/
noncomputable section
namespace DyadicRank.MomentTail
open Cache.Slots.Deferred.Direct
open Route Sieve.Pinned
open MomentGrid (rankScale)
variable {n : ℕ}

def overrun (N : Input n) (r p : ℕ) := walks N - window n (Arena.entries N) r p

theorem overrun_le (N : Input n) (r p : ℕ) :
    overrun N r p ≤ min (mixed N r - n*rankScale r p) (n*(arcCount N - rankScale r p)) := by
  have hm := walks_mixed N r
  have ha := walks_arcs N
  have he := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 (arcCount_le N))
  unfold overrun window
  rw [Nat.mul_sub]
  exact le_min (by omega) (by omega)

theorem overrun_iff (N : Input n) (r p : ℕ) :
    overrun N r p = 0 ↔ walks N ≤ window n (Arena.entries N) r p := by
  unfold overrun
  omega

end DyadicRank.MomentTail
