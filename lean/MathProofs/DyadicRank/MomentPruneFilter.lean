import MathProofs.DyadicRank.MomentPruneSupport

/-! Filter the raw lists in their enumeration order.
A surviving neighbor still appears with its original multiplicity. -/
noncomputable section
namespace DyadicRank.MomentPrune
open Finset Route Sieve.Pinned
variable {n : ℕ}

def prune (s : Masks n) (N : Input n) : Input n :=
  fun x => (N x).filter (keep s x)

theorem mem_prune (s : Masks n) (N : Input n) (x y : Fin n) :
    y ∈ prune s N x ↔ y ∈ N x ∧ keep s x y = true :=
  List.mem_filter

theorem loopless (s : Masks n) {N : Input n} (hn : ∀ x, x ∉ N x) (x : Fin n) :
    x ∉ prune s N x :=
  fun h => hn x ((mem_prune s N x x).mp h).1

theorem entries_le (s : Masks n) (N : Input n) :
    Arena.entries (prune s N) ≤ Arena.entries N :=
  sum_le_sum fun _ _ => List.length_filter_le _ _

theorem walks_le (s : Masks n) (N : Input n) : walks (prune s N) ≤ walks N := by
  unfold walks
  refine sum_le_sum fun a _ => Nat.mul_le_mul (card_le_card ?_) (card_le_card ?_)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,((mem_prune s N x a).mp (mem_filter.mp hx).2).1⟩
  · intro y hy
    exact List.mem_toFinset.mpr ((mem_prune s N a y).mp (List.mem_toFinset.mp hy)).1

end DyadicRank.MomentPrune
