import MathProofs.DyadicRank.StoredPivotHost
import MathProofs.DyadicRank.MomentLocalRank

/-! The modular strip schedule is within the same host quota at
every prime. The arithmetic units here have no bit width attached. -/
noncomputable section
namespace DyadicRank.StoredPivot
open Finset
open MomentLocal (quota)
variable {n r q p : ℕ} [Fact q.Prime]

def rate (h : ℕ) := probe h + (row h+2)*h

theorem quota_bound (o : Order (Fin n)) (N : Fin n → List (Fin n))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (hk : bounded (Sparse.host N) r (depth o) o.vertices) :
    fees q N (depth o) o.vertices ≤ quota n (Arena.entries N) r p * rate (depth o) := by
  have he : Sparse.arcs N univ univ ≤ Arena.entries N :=
    sum_le_sum fun i _ => (card_le_card inter_subset_left).trans (N i).toFinset_card_le
  have hd : Nat.clog 2 n = depth o := by rw [depth,Arena.length_eq]
  have h := host_bound (q := q) N _ _ hr hk o.nodup
  dsimp only at h
  rw [o.covers,card_univ,Fintype.card_fin,hd] at h
  let Q := quota n (Arena.entries N) r p
  let d := depth o
  have hs := MomentGrid.square_le_scale hr hp
  have hx : Sparse.arcs N univ univ * r ≤ Q :=
    (Nat.mul_le_mul_right _ he).trans (Nat.le_add_right _ _)
  have hy : n*r^2 ≤ Q :=
    (Nat.mul_le_mul (Nat.le_succ n) hs).trans (Nat.le_add_left _ _)
  have hz : n*r ≤ Q := (Nat.mul_le_mul_left n
    (show r ≤ r^2 by rw [sq]; exact Nat.le_mul_of_pos_right _ hr)).trans hy
  refine h.trans ?_
  calc
    _ = probe d * (Sparse.arcs N univ univ * r) + (row d * (n*r^2) + 2*(n*r))*d := by
      unfold d
      ring
    _ ≤ probe d*Q + (row d*Q + 2*Q)*d :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hx) (Nat.mul_le_mul_right _
        (Nat.add_le_add (Nat.mul_le_mul_left _ hy) (Nat.mul_le_mul_left _ hz)))
    _ = _ := by unfold Q d rate; ring

end DyadicRank.StoredPivot
