import MathProofs.DyadicRank.StoredOrderMass

/-! These are obstructions to the two expansion tests. They
make no assertion about other compilers or minimum tape length. -/
noncomputable section
namespace DyadicRank.StoredOrder
open Finset
open MomentLocal (quota)
open MomentGrid (rankScale)
open StoredQuot (count labels)
open StoredCover (visits)
variable {m : ℕ}

theorem entries_le (n : ℕ) : Arena.entries (tournament n) ≤ n*n := by
  calc
    _ ≤ ∑ _x : Fin n, n := by
      refine sum_le_sum fun x _ => ?_
      rw [tournament,length_toList]
      exact (card_le_univ _).trans_eq (Fintype.card_fin n)
    _ = _ := by rw [sum_const,Nat.nsmul_eq_mul,card_univ,Fintype.card_fin]

theorem quota_le (n p : ℕ) :
    quota n (Arena.entries (tournament n)) 1 p ≤ n*n+n+1 := by
  have hs : rankScale 1 p ≤ 1 := by
    simpa only [one_pow] using MomentObstruction.scale_le (show 1 ≤ 1 by decide) p
  have hu := Nat.mul_le_mul_left (n+1) hs
  rw [Nat.mul_one] at hu
  rw [quota,Nat.mul_one,Nat.add_assoc (n*n)]
  exact Nat.add_le_add (entries_le n) hu

theorem both_miss (c p : ℕ) (hm : 13*c < m) :
    let N := tournament (3*m)
    let Q := quota (3*m) (Arena.entries N) 1 p
    c*Q < count N (labels N) ∧ c*Q < visits N := by
  have hp : 0 < m := by omega
  have hq : quota (3*m) (Arena.entries (tournament (3*m))) 1 p ≤ 13*(m*m) := by
    refine (quota_le _ _).trans ?_
    rw [show 3*m*(3*m) = 9*(m*m) by ring]
    have ht : m ≤ m*m := Nat.le_mul_of_pos_right m hp
    omega
  have hc : c*quota (3*m) (Arena.entries (tournament (3*m))) 1 p < m^3 := by
    calc
      _ ≤ c*(13*(m*m)) := Nat.mul_le_mul_left _ hq
      _ = (13*c)*(m*m) := by ring
      _ < m*(m*m) := Nat.mul_lt_mul_of_pos_right hm (Nat.mul_pos hp hp)
      _ = _ := by ring
  exact ⟨hc.trans_le (both_counts m).1,hc.trans_le (both_counts m).2⟩

theorem obstruction (c p : ℕ) :
    ∃ (n : ℕ) (N : Route.Input n) (o : Order (Fin n)),
      (∀ x, x ∉ N x) ∧ bounded (Sparse.host N) 1 (depth o) o.vertices ∧
      c*quota n (Arena.entries N) 1 p < min (count N (labels N)) (visits N) := by
  let m := 13*c+1
  obtain ⟨hq,hv⟩ := both_miss (m := m) c p (Nat.lt_succ_self _)
  exact ⟨3*m,tournament (3*m),natural (3*m),loopless,rank_one _,lt_min hq hv⟩

end DyadicRank.StoredOrder
