import MathProofs.DyadicRank.MomentPeelBound
import MathProofs.DyadicRank.MomentDuoRank

/-! The rank parameter r in the target need not bound the ranks
on the extracted side for the numerical estimate to hold. A sum of
local tile costs suffices in place of a single uniform bound. -/
noncomputable section
namespace DyadicRank.MomentPeel
open MomentIsland (part)
open MomentLocal (quota)
open MomentGrid (rankScale)
open MomentShelter (factor)
open MomentTwin (Undirected)
open MomentWire (Cells)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p d r c a M : ℕ} {N : Input n} {f : Fin n → Bool} {o : Order (Fin n)} {w : Rows n p}

theorem absorbed (hn : ∀ x, x ∉ N x) (hu : Undirected N) (hf : Eligible N f)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (hc : Cover (part N f true) (2+p) 6 (depth o) o.vertices a)
    (ha : a ≤ c*quota n (Arena.entries N) r p) (s : Cells) :
    Priced o N M w s ((3+c)*quota n (Arena.entries N) r p) := by
  refine priced hn hm hw (by omega) ((filtered_bound M w hn hu hf hc).trans ?_) s
  rw [Nat.add_mul]
  exact Nat.add_le_add (MomentDuo.baseline hr hp) ha

theorem fixed_rank (hn : ∀ x, x ∉ N x) (hu : Undirected N) (hf : Eligible N f)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (hd : bounded (Sparse.host (part N f true)) d (depth o) o.vertices) (s : Cells) :
    Priced o N M w s ((3+2*factor (2^d-1) p)*quota n (Arena.entries N) r p) := by
  refine absorbed hn hu hf hm hw hr hp (ranked _ _ hd) ?_ s
  have ht := (MomentShore.tree_rows o).trans
    (Nat.mul_le_mul_right 2 (MomentLocal.quota_base n (Arena.entries N) hr hp).1)
  change 2^depth o * factor (2^d-1) p ≤ _
  exact (Nat.mul_le_mul_right _ ht).trans_eq (by ring)

theorem variable_rank (hn : ∀ x, x ∉ N x) (hu : Undirected N) (hf : Eligible N f)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (hd : bounded (Sparse.host (part N f true)) d (depth o) o.vertices)
    (ht : factor (2^d-1) p ≤ rankScale r p) (s : Cells) :
    Priced o N M w s (5*quota n (Arena.entries N) r p) := by
  refine absorbed (c := 2) hn hu hf hm hw hr hp (ranked _ _ hd) ?_ s
  exact (Nat.mul_le_mul (MomentShore.tree_rows o) ht).trans
    ((show (n+1)*2*rankScale r p = 2*((n+1)*rankScale r p) by ring).le.trans
      (Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)))

end DyadicRank.MomentPeel
