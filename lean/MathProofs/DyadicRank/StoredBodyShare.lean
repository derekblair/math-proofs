import MathProofs.DyadicRank.StoredBodySavings
import MathProofs.DyadicRank.StoredBodyFlow

/-! Distribute the common product over an endpoint sum in both
coordinates. No use is made of the collision packet invariant. -/
noncomputable section
namespace DyadicRank.StoredBody.Runs
open StoredWalk
variable {n p q : ℕ} (v : ℕ → PairMod q)

theorem split_sum (a : Fin n) (zs : List (Fin n)) (x y : Expr) (is : List (Fin p)) :
    eval combineJet v (chain true (factor a zs) (.join false x y) is) =
      combineJet false (eval combineJet v (chain true (factor a zs) x is))
        (eval combineJet v (chain true (factor a zs) y is)) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [chain,eval,ih,combineJet,Prod.mk.injEq]
    constructor <;> ring

theorem push_eval (p : ℕ) (a : Fin n) (t : Pair n) (bs : List (Group n)) :
    eval combineJet v (assemble p a (push t bs)) =
      combineJet false (eval combineJet v (piece p a t)) (eval combineJet v (assemble p a bs)) := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    rw [push]
    split
    · rename_i h
      simp only [assemble,chain,eval,block,piece,h,split_sum,combineJet,add_assoc]
    · rfl

theorem expr_eval (p : ℕ) (N : Graph n) (a : Fin n) :
    eval combineJet v (expr p N a) = eval combineJet v (formula p N a) := by
  unfold expr formula
  induction work N with
  | nil => rfl
  | cons t ts ih => rw [group,push_eval,ih,chain,eval]

end DyadicRank.StoredBody.Runs
