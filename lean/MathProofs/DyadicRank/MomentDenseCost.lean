import MathProofs.DyadicRank.MomentDenseRows
import MathProofs.DyadicRank.MomentDenseKeep

/-! Even a refusal comes after the full sizing pass for this
writer. The lower bound therefore holds on both branches. -/
noncomputable section
namespace DyadicRank.MomentDense
open MomentWire (run prepare test need port Cells)
open MomentLocal (quota)
open MomentGrid (rankScale)
open Sieve.Pinned (Rows)
variable {n r p : ℕ}

theorem size_run (o : Order (Fin n)) (N : Route.Input n) (M : ℕ)
    (w : Rows n p) (s t : Cells) :
    (MomentKey.program o N p).expr.size ≤ (run o N M w s t).2 := by
  have h : (MomentKey.program o N p).expr.size ≤ prepare o N M p := by
    unfold prepare
    exact (MomentObstruction.size_fee M _).trans
      ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))
  cases he : (test (need o N M p) (port n M p) s t).1
  · simp only [run,he,Bool.false_eq_true,ite_false]
    exact h.trans (Nat.le_add_right _ _)
  · simp only [run,he,ite_eq_left rfl]
    exact h.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

theorem gap (hr : 1 ≤ r) (hp : 3 ≤ p) :
    r*quota (2*r) (2*r*(2*r-2)) r p < (2*r+1)^(2+p) := by
  have he : 2*r*(2*r-2)*r ≤ 4*r^p := by
    calc
      _ ≤ 2*r*(2*r)*r :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      _ = 4*r^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right hr hp)
  have hx : r*(2*r+5) < (2*r+1)^2 := by
    have hm := Nat.le_mul_of_pos_right r hr
    rw [show (2*r+1)^2 = 4*(r*r)+4*r+1 by ring,show r*(2*r+5) = 2*(r*r)+5*r by ring]
    omega
  calc
    _ ≤ r*(4*r^p + (2*r+1)*r^p) := Nat.mul_le_mul_left _ (Nat.add_le_add he
      (Nat.mul_le_mul_left _ (MomentObstruction.scale_le hr p)))
    _ = r*(2*r+5)*r^p := by ring
    _ < (2*r+1)^2*r^p := Nat.mul_lt_mul_of_pos_right hx (pow_pos hr p)
    _ ≤ (2*r+1)^(2+p) := by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

end DyadicRank.MomentDense
