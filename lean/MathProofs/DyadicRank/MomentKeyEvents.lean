import MathProofs.DyadicRank.MomentKeyDraw
import MathProofs.DyadicRank.MomentEmitPeak

/-! Each report appears once as an item of the inner loop, with
two stack pushes at the product. An empty loop still has an opening.
Use a common factor for the worst possible terminal stack length. -/
noncomputable section
namespace DyadicRank.MomentKey
open Finset Tape.Formula
variable {I J V : Type} {n h : ℕ}

def FitsBudget (h : ℕ) (x : Ticket J) := x.events ≤ x.expr.size*(h+1)

theorem size_one (x : Tape.Formula J) : 1 ≤ x.size := by
  cases x with
  | lit _ => exact le_rfl
  | leaf _ => exact Nat.le_succ _
  | node _ _ _ => exact Nat.succ_pos _

theorem loop_budget (s : Finset V) (f : V → Ticket J)
    (hf : ∀ a, FitsBudget h (f a)) : FitsBudget h (loop s f) := by
  simp only [FitsBudget,loop,size_gather,Nat.add_mul,Finset.sum_mul,Nat.one_mul]
  refine Nat.add_le_add (Nat.succ_pos _) (sum_le_sum fun a _ => ?_)
  exact Nat.add_le_add (hf a) (Nat.succ_pos _)

theorem both_budget {a b : Ticket J} (ha : FitsBudget h a) (hb : FitsBudget h b) :
    FitsBudget h (both a b) := by
  simp only [FitsBudget,both,size,Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add (Nat.add_le_add ha hb) (Nat.succ_pos _)

variable [DecidableEq I] (E : I → I → Prop)

theorem draw_budget (d : ℕ) (vs : List (Fin n)) (P : ℕ → Book n)
    (A : Finset I) (fs : List (Frame n I)) (hh : fs.length+d ≤ h) :
    FitsBudget h (draw E (plan d vs P).1 A fs) := by
  induction d generalizing vs P A fs with
  | zero =>
    change fs.length+1 ≤ _ * (h+1)
    exact (Nat.succ_le_succ (show fs.length ≤ h by omega)).trans
      ((Nat.one_mul _).symm.le.trans (Nat.mul_le_mul_right _ (size_one _)))
  | succ d ih =>
    simp only [plan,draw]
    split
    · change 1 ≤ 1*(h+1)
      rw [Nat.one_mul]
      exact Nat.succ_pos _
    · refine loop_budget _ _ fun B => loop_budget _ _ fun a => ?_
      refine both_budget (ih _ _ _ _ ?_) (ih _ _ _ _ ?_) <;> rw [List.length_cons] <;> omega

theorem draw_peak (d : ℕ) (vs : List (Fin n)) (P : ℕ → Book n)
    (A : Finset I) (fs : List (Frame n I)) :
    (draw E (plan d vs P).1 A fs).expr.peak ≤ 3*d+2 := by
  induction d generalizing vs P A fs with
  | zero => exact MomentEmit.tip_peak _ _ _ _ _
  | succ d ih =>
    simp only [plan,draw]
    split
    · exact Nat.zero_le _
    · rw [show 3*(d+1)+2 = 3*d+2+1+1+1 by omega]
      refine peak_gather _ _ _ fun _ => ?_
      refine peak_gather _ _ _ fun _ => ?_
      exact MomentEmit.product_peak (ih _ _ _ _) (ih _ _ _ _)

end DyadicRank.MomentKey
