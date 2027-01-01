import MathProofs.DyadicRank.MomentObstructionRank
import MathProofs.DyadicRank.MomentObstructionCost
import MathProofs.DyadicRank.MomentScalePath

/-! On a crossing matching even a factor r above the desired
incidence and row count is insufficient for this particular
unpruned program. The host can depend on the given order. -/
noncomputable section
namespace DyadicRank.MomentObstruction
open Sieve Sieve.Pinned
open MomentGrid (rankScale)
variable {r p : ℕ}

theorem scale_le (hr : 1 ≤ r) (p : ℕ) : rankScale r p ≤ r^p := by
  have he : exponent p MomentGrid.w ≤ p := by
    unfold exponent
    exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (by norm_num [MomentGrid.w]))
  apply Nat.ceil_le.mpr
  rw [Nat.cast_pow,← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr) he

theorem power_gap (hr : 1 ≤ r) (hp : 1 ≤ p) :
    r*(2*r*r + (2*r+1)*rankScale r p) < (2*r+1)^(2+p) := by
  have h : r ≤ r^p := (pow_one r).symm.le.trans (Nat.pow_le_pow_right hr hp)
  have hq : r*(4*r+1) < (2*r+1)^2 := by
    rw [show (2*r+1)^2 = r*(4*r+1) + (3*r+1) by ring]
    omega
  calc
    _ ≤ r*(2*r*r^p + (2*r+1)*r^p) := Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_left _ (scale_le hr p)))
    _ = r*(4*r+1)*r^p := by ring
    _ < (2*r+1)^2*r^p := Nat.mul_lt_mul_of_pos_right hq (pow_pos hr p)
    _ ≤ (2*r+1)^(2+p) := by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

set_option maxHeartbeats 800000 in
theorem matching_gap (o : Order (Fin (2*r))) (hr : 1 ≤ r) (hp : 1 ≤ p) :
    ∃ f : Fin (2*r) → Fin (2*r),
      Paired f (left o.vertices).toFinset (right o.vertices).toFinset ∧
      (∀ x, x ∉ links f x) ∧ Arena.entries (links f) = 2*r ∧
      bounded (Sparse.host (links f)) r (depth o) o.vertices ∧
      (cut (Sparse.host (links f)) (left o.vertices).toFinset (right o.vertices).toFinset).rank = r ∧
      r*(Arena.entries (links f)*r + (2*r+1)*rankScale r p) <
        (MomentKey.program o (links f) p).expr.size ∧
      ∀ (M : ℕ) (w : Rows (2*r) p) (old : InitialBank (WordSieve.bound (2*r) M p)),
        r*(Arena.entries (links f)*r + (2*r+1)*rankScale r p) <
          (MomentKey.write o (links f) M w old).2 := by
  obtain ⟨f,hf,hn,he,hb,ht,hl⟩ := matching o hr
  have h := (power_gap hr hp).trans_le (hl p)
  refine ⟨f,hf,hn,he,hb,ht,?_,?_⟩
  · rw [he]
    exact h
  · intro M w old
    rw [he]
    exact h.trans_le (size_charge o (links f) M w old)

end DyadicRank.MomentObstruction
