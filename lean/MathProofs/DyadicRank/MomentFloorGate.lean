import MathProofs.DyadicRank.MomentFloorSize
import MathProofs.DyadicRank.MomentReuseRank

/-! The writer sizes its program before the probe. The same local
quantity thus bounds both the request and the refusal bill from below. -/
noncomputable section
namespace DyadicRank.MomentFloor
open MomentLocal (root)
open MomentReuse (capacity run)
open MomentWire (Cells probe prepare)
open Route (Input)
open Sieve.Pinned (Rows)
variable {n p : ℕ}

theorem request_lower (o : Order (Fin n)) (N : Input n) (M p : ℕ) :
    (root o N p+1)*2 ≤ capacity o N M p := by
  refine le_trans ?_ (le_max_left _ _)
  unfold MomentWire.need MomentWire.space MomentEmit.footprint
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_add_left _ _)
  exact Nat.mul_le_mul (Nat.succ_le_succ (sandwich o N p).1)
    (by unfold Tape.Ram.frameBits; omega)

theorem charge_lower (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) :
    root o N p ≤ (run o N M w s).2 := by
  have h : root o N p ≤ prepare o N M p := by
    have hl := (sandwich o N p).1
    rw [MomentWire.length_eq] at hl
    unfold prepare
    exact hl.trans ((MomentObstruction.size_fee M _).trans
      ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)))
  cases he : (probe (capacity o N M p) s).1
  · simp only [run,he,Bool.false_eq_true,ite_false]
    exact h.trans (Nat.le_add_right _ _)
  · simp only [run,he,ite_eq_left rfl]
    exact h.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

end DyadicRank.MomentFloor
