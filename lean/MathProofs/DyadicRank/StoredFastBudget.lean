import MathProofs.DyadicRank.StoredFastVisit
import MathProofs.DyadicRank.StoredCutBudget

/-! The only global rank hypothesis is a dyadic cap in the given
order. Neither pair-incidence nor a local power sum is assumed. -/
noncomputable section
namespace DyadicRank.StoredFast
open Finset
open StoredCut (stretch price grow row_bound multiplier)
open MomentGrid (rankScale)
open MomentLocal (quota)
variable {n p r : ℕ}

def factor (d p b : ℕ) := StoredCut.rows d p b + stretch d p*rate p b
def coefficient (d p b : ℕ) := (factor d p b+1)*multiplier p+2

theorem row_room (n e : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    (n+2*e)*r ≤ 2*quota n e r p := by
  have hu : r ≤ rankScale r p :=
    (show r ≤ r^2 by rw [sq]; exact Nat.le_mul_of_pos_right _ hr).trans
      (MomentGrid.square_le_scale hr hp)
  have hx := Nat.mul_le_mul_left n hu
  unfold quota
  rw [Nat.add_mul,Nat.mul_assoc,Nat.succ_mul n]
  omega

theorem root_bound (o : Order (Fin n)) (N : Fin n → List (Fin n)) (b : ℕ)
    (hr : 1 ≤ r) (hp : 3 ≤ p) :
    work p ((depth o+2)*r) b (depth o) n (∑ x, price N (4*b+1) (grow p 0) x) ≤
      quota n (Arena.entries N) r p * factor (depth o) p b := by
  let d := depth o
  have hx : 2*d*n+6*2^d ≤ (n+1)*(2*d+12) := by
    have ht : 2^d ≤ (n+1)*2 := MomentShore.tree_rows o
    rw [show (n+1)*(2*d+12) = 2*d*n+2*d+12*(n+1) by ring]
    omega
  have hy := Nat.mul_le_mul hx (Nat.mul_le_mul_right (rate p b) (scale d p r))
  unfold work treeCost factor
  rw [Nat.mul_add (quota _ _ _ _)]
  refine (Nat.sub_le _ _).trans (Nat.add_le_add (row_bound d (row_room _ _ hr hp)) ?_)
  exact hy.trans ((show (n+1)*(2*d+12)*((d+2)^p*rankScale r p*rate p b) =
    (n+1)*rankScale r p*(stretch d p*rate p b) by unfold stretch; ring).le.trans
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))

theorem code_bound (n e d b : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    (quota n e r p*factor d p b+1)*multiplier p+2 ≤ quota n e r p*coefficient d p b := by
  have hq : 1 ≤ quota n e r p := (show 1 ≤ n+1 by omega).trans (MomentLocal.quota_base n e hr hp).1
  exact (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add le_rfl hq))
    (Nat.le_mul_of_pos_left 2 hq)).trans_eq (by unfold coefficient; ring)

end DyadicRank.StoredFast
