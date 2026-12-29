import MathProofs.DyadicRank.StoredChainGapLabels
import MathProofs.DyadicRank.StoredCoverSelect

/-! Every strict walk of the increasing tournament survives.
Both expansion tests retain the whole walk count. -/
noncomputable section
namespace DyadicRank.StoredChain.Gap
open Finset
open Route (Input)
open Sieve.Pinned (sources walks)
open StoredQuot (count labels)
open StoredCover (load)
open MomentLocal (quota)
open MomentGrid (rankScale)
variable {m : ℕ} {D : Prop}

theorem Rule.cubic {B : Input (3*m)} (h : Rule B D) : m^3 ≤ count B (labels B) := by
  let T := StoredOrder.tournament (3*m)
  have ha (x y : Fin (3*m)) (hy : y ∈ T x) : y ∈ B x :=
    (h x y).mpr (Or.inl ((StoredOrder.arc x y).mp hy))
  rw [h.total]
  refine ((StoredOrder.both_counts m).1.trans (StoredQuot.count_le T _)).trans ?_
  unfold walks
  refine sum_le_sum fun a _ => Nat.mul_le_mul (card_le_card ?_) (card_le_card ?_)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,ha x a (mem_filter.mp hx).2⟩
  · intro y hy
    exact List.mem_toFinset.mpr (ha a y (List.mem_toFinset.mp hy))

theorem load_floor (m : ℕ) : m^3 ≤ load (hostList (3*m)) :=
  le_min (strict_rule (3*m)).cubic (closed_rule (3*m)).cubic

theorem entries_le (n : ℕ) : Arena.entries (hostList n) ≤ n*n := by
  calc
    _ ≤ ∑ _x : Fin n, n := by
      refine sum_le_sum fun x _ => ?_
      rw [hostList,length_toList]
      exact (card_le_univ _).trans_eq (Fintype.card_fin n)
    _ = _ := by rw [sum_const,Nat.nsmul_eq_mul,card_univ,Fintype.card_fin]

theorem quota_le (n p : ℕ) :
    quota n (Arena.entries (hostList n)) 1 p ≤ n*n+n+1 := by
  have hs : rankScale 1 p ≤ 1 := by
    simpa only [one_pow] using MomentObstruction.scale_le (show 1 ≤ 1 by decide) p
  have hu := Nat.mul_le_mul_left (n+1) hs
  rw [Nat.mul_one] at hu
  rw [quota,Nat.mul_one,Nat.add_assoc (n*n)]
  exact Nat.add_le_add (entries_le n) hu

theorem quota_lt (c p : ℕ) (hm : 13*c < m) :
    c*quota (3*m) (Arena.entries (hostList (3*m))) 1 p < m^3 := by
  have hp : 0 < m := by omega
  have hq : quota (3*m) (Arena.entries (hostList (3*m))) 1 p ≤ 13*(m*m) := by
    refine (quota_le _ _).trans ?_
    rw [show 3*m*(3*m) = 9*(m*m) by ring]
    have ht : m ≤ m*m := Nat.le_mul_of_pos_right m hp
    omega
  calc
    _ ≤ c*(13*(m*m)) := Nat.mul_le_mul_left _ hq
    _ = (13*c)*(m*m) := by ring
    _ < m*(m*m) := Nat.mul_lt_mul_of_pos_right hm (Nat.mul_pos hp hp)
    _ = _ := by ring

end DyadicRank.StoredChain.Gap
