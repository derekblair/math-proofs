import MathProofs.DyadicRank.StoredBitPartitions
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Ring

/-! The signed multiplier can be formed in the ring of the call,
without factorial division. The equality with the block formula
uses only the restricted growth condition. -/
namespace DyadicRank.StoredBit.Mix

theorem below_opened {w : List ℕ} {i : ℕ} (hi : i ∈ w) : i < opened w := by
  induction w with
  | nil => simp at hi
  | cons a w ih =>
    rw [opened]
    rcases List.mem_cons.mp hi with rfl | h
    · omega
    · have := ih h
      omega

theorem opened_mem {w : List ℕ} (hw : restricted w) {i : ℕ} (hi : i < opened w) :
    i ∈ w := by
  induction w with
  | nil => simp [opened] at hi
  | cons a w ih =>
    rw [opened] at hi
    rw [restricted] at hw
    by_cases h : i = a
    · exact List.mem_cons.mpr (.inl h)
    · exact List.mem_cons_of_mem _ (ih hw.2 (by omega))

variable (K : Type) [CommRing K]

def mu : List ℕ → K
  | [] => 1
  | i :: w =>
    if i = opened w then mu w else (w.count i : K) * (-mu w)

def block (m : ℕ) : K := (-1 : K) ^ (m - 1) * ((m - 1).factorial : K)

theorem block_succ {m : ℕ} (hm : 0 < m) :
    block K (m + 1) = (m : K) * (-block K m) := by
  cases m with
  | zero => omega
  | succ m =>
    simp only [block, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    ring

theorem mu_blocks {w : List ℕ} (hw : restricted w) :
    mu K w = ∏ i ∈ w.toFinset, block K (w.count i) := by
  induction w with
  | nil => simp [mu]
  | cons i w ih =>
    rw [restricted] at hw
    rw [mu, ih hw.2, List.toFinset_cons]
    by_cases h : i = opened w
    · have hn : i ∉ w := fun hi => (ne_of_lt (below_opened hi)) h
      rw [ite_eq_left h, Finset.prod_insert (show i ∉ w.toFinset by simpa using hn), List.count_cons_self,
        List.count_eq_zero.mpr hn, show block K (0 + 1) = 1 by simp [block], one_mul]
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [List.count_cons_of_ne (show i ≠ j from fun e => hn (e ▸ List.mem_toFinset.mp hj))]
    · have hi := opened_mem hw.2 (show i < opened w by omega)
      have ht := List.mem_toFinset.mpr hi
      rw [ite_eq_right h, Finset.insert_eq_of_mem ht, ← Finset.mul_prod_erase _ (fun j => block K (w.count j)) ht,
        ← Finset.mul_prod_erase _ (fun j => block K ((i :: w).count j)) ht,
        List.count_cons_self, block_succ K (List.count_pos_iff.mpr hi)]
      have he : (∏ j ∈ w.toFinset.erase i, block K ((i :: w).count j)) =
          ∏ j ∈ w.toFinset.erase i, block K (w.count j) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [List.count_cons_of_ne (Finset.ne_of_mem_erase hj).symm]
      rw [he]
      ring

end DyadicRank.StoredBit.Mix
