import MathProofs.DyadicRank.MomentKeyPrice

/-! Syntax transfers alone dominate the instruction count. This
lower bound concerns the charge assigned by the keyed writer. -/
noncomputable section
namespace DyadicRank.MomentObstruction
open MomentEmit (sizeUp fee traffic pair)
open Sieve Sieve.Pinned
variable {n p : ℕ}

theorem size_cells {J : Type} (f : Tape.Formula J) :
    f.size ≤ (sizeUp f).cells * 2 := by
  induction f with
  | lit _ => exact (by decide : 1 ≤ 1*2)
  | leaf _ => exact (by decide : 2 ≤ 1*2)
  | node m a b ih ig =>
    simp only [Tape.Formula.size,sizeUp,pair]
    omega

theorem traffic_two (h d t p : ℕ) : 2 ≤ traffic h d t p := by
  unfold traffic Cache.Slots.transfer
  exact (show 2 ≤ 3+t by omega).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem size_fee (M : ℕ) (f : MomentSingle.Expr n p) :
    f.size ≤ fee M (sizeUp f) := by
  unfold fee
  exact ((size_cells f).trans (Nat.mul_le_mul_left _ (traffic_two _ _ _ _))).trans
    (Nat.le_add_left _ _)

theorem size_charge (o : Order (Fin n)) (N : Route.Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :
    (MomentKey.program o N p).expr.size ≤ (MomentKey.write o N M w old).2 := by
  dsimp only [MomentKey.write,MomentEmit.run]
  exact (size_fee M _).trans ((Nat.le_add_right _ _).trans
    ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)))

end DyadicRank.MomentObstruction
