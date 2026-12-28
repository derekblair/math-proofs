import MathProofs.DyadicRank.StoredQuotComplete

/-! Compare the preflight count with any fixed multiple of
the quota at rank one, uniformly in the number of paths. -/
noncomputable section
namespace DyadicRank.StoredQuot
open MomentTail (complete complete_counts)
open MomentGrid (rankScale)
open MomentLocal (quota)
variable {n : ℕ}

theorem gap (c p : ℕ) (hc : 3*c < n-1) :
    c*quota n (Arena.entries (complete n)) 1 p < count (complete n) (labels (complete n)) := by
  have hh : rankScale 1 p ≤ 1 := by
    simpa only [one_pow] using MomentObstruction.scale_le (show 1 ≤ 1 by decide) p
  have hn : n ≤ n*(n-1) := Nat.le_mul_of_pos_right _ (by omega)
  have he : 0 < n*(n-1) := by omega
  rw [quota,(complete_counts n).1,Nat.mul_one,complete_count]
  have hb := Nat.mul_le_mul_left (n+1) hh
  rw [Nat.mul_one] at hb
  calc
    _ ≤ c*(3*(n*(n-1))) := Nat.mul_le_mul_left _ (by omega)
    _ = n*(n-1)*(3*c) := by ring
    _ < n*(n-1)*(n-1) := Nat.mul_lt_mul_of_pos_left hc he
    _ = _ := by ring

theorem complete_miss (p : ℕ) (hn : 5 ≤ n) :
    attempt (complete n) p (quota n (Arena.entries (complete n)) 1 p) = none := by
  have h := gap (n := n) 1 p (by omega)
  rw [Nat.one_mul] at h
  rw [attempt_eq,ite_eq_right (not_le.mpr h)]

end DyadicRank.StoredQuot
