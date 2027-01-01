import MathProofs.DyadicRank.MomentDuoBlocks

/-! Absorb the right-hand cost into the original quota. A fixed
rank there allows any positive global rank parameter. A growing
rank there can also be paid from the incidence term. -/
noncomputable section
namespace DyadicRank.MomentDuo
open MomentLocal (quota)
open MomentGrid (scale_pos rankScale)
open MomentShelter (factor)
open MomentWire (Cells)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M r d e c : ℕ} {N : Input n} {o : Order (Fin n)} {w : Rows n p}

theorem baseline (hr : 1 ≤ r) (hp : 3 ≤ p) :
    3*n+2+3*e ≤ 3*quota n e r p := by
  have hn := Nat.le_mul_of_pos_right (n+1) (scale_pos hr hp)
  have he := Nat.le_mul_of_pos_right e hr
  unfold quota
  omega

theorem absorbed (hn : ∀ x, x ∉ N x) (h : Separate o N d)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (hc : 2^depth o * factor (2^d-1) p ≤ c*quota n (Arena.entries N) r p) (s : Cells) :
    Priced o N M w s ((3+c)*quota n (Arena.entries N) r p) := by
  refine priced hn hm hw (by omega) ((separated hn h M w).trans ?_) s
  rw [Nat.add_mul]
  exact Nat.add_le_add (baseline hr hp) hc

theorem fixed_right (hn : ∀ x, x ∉ N x) (h : Separate o N d)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hr : 1 ≤ r) (hp : 3 ≤ p) (s : Cells) :
    Priced o N M w s ((3+2*factor (2^d-1) p)*quota n (Arena.entries N) r p) := by
  refine absorbed hn h hm hw hr hp ?_ s
  have ht := (MomentShore.tree_rows o).trans
    (Nat.mul_le_mul_right 2 (MomentLocal.quota_base n (Arena.entries N) hr hp).1)
  exact (Nat.mul_le_mul_right _ ht).trans_eq (by ring)

theorem variable_right (hn : ∀ x, x ∉ N x) (h : Separate o N d)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (hd : factor (2^d-1) p ≤ rankScale r p) (s : Cells) :
    Priced o N M w s (5*quota n (Arena.entries N) r p) := by
  refine absorbed (c := 2) hn h hm hw hr hp ?_ s
  exact (Nat.mul_le_mul (MomentShore.tree_rows o) hd).trans
    ((show (n+1)*2*rankScale r p = 2*((n+1)*rankScale r p) by ring).le.trans
      (Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)))

end DyadicRank.MomentDuo
