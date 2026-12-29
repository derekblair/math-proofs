import MathProofs.DyadicRank.StoredBuildCorrection
import MathProofs.DyadicRank.StoredBuildVisitRounds

/-! Every shortened leaf fits the original fast quota whenever
the surviving arity is at most the target rank exponent. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Route (Input)
open MomentLocal (quota)
open MomentGrid (rankScale)
open StoredCut (price grow spend stretch)
variable {n j p r b : ℕ} {N : Input n}

theorem short_scale (hr : 1 ≤ r) (hj : 5*j + p/2 ≤ 5*p) : r^j ≤ rankScale r p := by
  have hx : 5*(j : ℝ) + ((p/2 : ℕ) : ℝ) ≤ 5*p := by exact_mod_cast hj
  have he : (j : ℝ) ≤ exponent p MomentGrid.w := by
    rw [exponent,MomentGrid.w]
    linarith
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_pow,← Real.rpow_natCast]
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr) he).trans (Nat.le_ceil _)

theorem short_spend (o : Order (Fin n)) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices) (hj : 5*j + p/2 ≤ 5*p) :
    spend N (price N (6*b+1) (grow p 2)) j (depth o) o.vertices 0 ≤
      quota n (Arena.entries N) r p * leafRate (depth o) p b := by
  let d := depth o
  let Q := quota n (Arena.entries N) r p
  have hl : j ≤ p := by omega
  have hd : 0+(d+1)*r+1 ≤ (d+2)*r := by rw [Nat.succ_mul (d+1)]; omega
  have he := StoredCut.spend_bound (p := j) (price N (6*b+1) (grow p 2)) _ _ o.nodup ha hd
  rw [o.covers] at he
  have hu := rows_le (b := b) (p := p) (N := N) d (StoredFast.row_room n (Arena.entries N) hr hp)
  have ht := (Nat.mul_le_mul_left (n+1) ((min_le_left (r^j) ((n+1)*r)).trans
    (short_scale hr hj))).trans (show (n+1)*rankScale r p ≤ Q from Nat.le_add_left _ _)
  have hs : stretch d j ≤ stretch d p :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hl)
  have hv := (StoredCut.load_root (p := j) o ha hr).trans (Nat.mul_le_mul ht hs)
  refine he.trans ((Nat.add_le_add
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right ((d+2)*r) hl)).trans hu)
    (Nat.mul_le_mul hv (show 4*j+10 ≤ 4*p+10 by omega))).trans_eq ?_)
  unfold leafRate
  change Q*rowRate d p b + Q*stretch d p*(4*p+10) = Q*(rowRate d p b + stretch d p*(4*p+10))
  ring

end DyadicRank.StoredBuild
