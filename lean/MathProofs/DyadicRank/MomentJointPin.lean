import MathProofs.DyadicRank.MomentJointPath
import MathProofs.DyadicRank.PinnedRoles

/-! Every valid assignment occurs on exactly one side. This
partitions contributions even at the shared pin, and requires
neither symmetric input nor positive weights. -/
noncomputable section
namespace DyadicRank.MomentJoint
open Finset
open Route (Input)
open Sieve.Pinned
variable {n p : ℕ} {N : Input n} {u : Fin n} {f : Fin n → Bool}

theorem summand_part (hc : Closed N u f) (hp : 2 ≤ p) (w : Rows n p)
    (x y : Fin n) (g : Fin p → Fin n) (b : Bool) :
    summand (part N u f b) w x y g =
      if edge u f x y = b then summand N w x y g else 0 := by
  by_cases hxy : x ≠ y
  · have he := valid_iff (g := g) hc hp hxy b
    unfold Valid at he
    simp only [summand,ite_eq_left hxy,he]
    by_cases h : edge u f x y = b <;> simp [h]
  · simp only [summand,ite_eq_right hxy,ite_self]

theorem summand_eq (hc : Closed N u f) (hp : 2 ≤ p) (w : Rows n p)
    (x y : Fin n) (g : Fin p → Fin n) :
    summand (part N u f false) w x y g + summand (part N u f true) w x y g =
      summand N w x y g := by
  rw [summand_part hc hp,summand_part hc hp]
  cases edge u f x y <;> simp

theorem entry_eq (hc : Closed N u f) (hp : 2 ≤ p) (w : Rows n p) (i : Role p) (a : Fin n) :
    entry (part N u f false) w i a + entry (part N u f true) w i a = entry N w i a := by
  unfold entry
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun g _ => ?_
  by_cases h : imageOf x y g i = a
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h]
    exact summand_eq hc hp w x y g
  · simp only [ite_eq_right h,add_zero]

end DyadicRank.MomentJoint
