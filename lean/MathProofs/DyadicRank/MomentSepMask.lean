import MathProofs.DyadicRank.MomentSepPaths

/-! Mask only the two endpoint weights. Equal two-step path
sets on the selected rectangle suffice for every signed pin. -/
noncomputable section
namespace DyadicRank.MomentSep
open Finset
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M : ℕ} {N G : Input n} {a c : Flag n} {w : Rows n p}

def box (w : Rows n p) (a c : Flag n) : Rows n p
  | .inl false => fun x => if a x then w (.inl false) x else 0
  | .inl true => fun x => if c x then w (.inl true) x else 0
  | .inr i => w (.inr i)

theorem small_box (hw : ∀ j, small M (w j)) (a c : Flag n) :
    ∀ j, small M (box w a c j) := by
  intro j x
  cases j with
  | inl k =>
    cases k <;> simp only [box] <;> split <;> first | exact hw _ x | simp
  | inr i => exact hw (.inr i) x

theorem full_box (w : Rows n p) : box w allV allV = w := by
  funext i x
  cases i with
  | inl k => cases k <;> rfl
  | inr => rfl

theorem on_box (N : Input n) (w : Rows n p) (a c : Flag n)
    (x y : Fin n) (g : Fin p → Fin n) :
    summand N (box w a c) x y g =
      if a x = true ∧ c y = true then summand N w x y g else 0 := by
  cases ha : a x <;> cases hc : c y <;> simp [summand,monomial,box,ha,hc]

theorem entry_box (h : Paths N G a c) (w : Rows n p) :
    entry G (box w a c) = entry N (box w a c) := by
  funext i v
  unfold entry
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun g _ => ?_
  rw [on_box,on_box]
  by_cases ht : a x = true ∧ c y = true
  · simp only [ite_eq_left ht,summand,h x y ht.1 ht.2]
  · simp only [ite_eq_right ht]

end DyadicRank.MomentSep
