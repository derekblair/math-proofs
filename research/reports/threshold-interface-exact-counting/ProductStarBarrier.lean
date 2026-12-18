import Std.Tactic
namespace ProductStarBarrier

def atom (x s : Nat) : Int := if x = s then 1 else 0

def mixed (x l r c s : Nat) : Int :=
  atom x s - atom l s - atom r s + atom c s

theorem four_distinct (x l r c : Nat)
  (hxl : x ≠ l) (hxr : x ≠ r) (hxc : x ≠ c)
  (hlr : l ≠ r) (hlc : l ≠ c) (hrc : r ≠ c) :
  ([x,l,r,c].map (fun s => (mixed x l r c s).natAbs)).sum = 4 := by
  simp [mixed, atom, hxl, hxr, hxc, hlr, hlc, hrc,
    Ne.symm hxl, Ne.symm hxr, Ne.symm hxc, Ne.symm hlr, Ne.symm hlc, Ne.symm hrc]

theorem other_zero (x l r c s : Nat)
    (hx : x ≠ s) (hl : l ≠ s) (hr : r ≠ s) (hc : c ≠ s) :
    mixed x l r c s = 0 := by
  simp [mixed, atom, hx, hl, hr, hc]

theorem no_left (x r s : Nat) : mixed x x r r s = 0 := by
  unfold mixed
  omega

theorem no_right (x l s : Nat) : mixed x l x l s = 0 := by
  unfold mixed
  omega

def gate2 (a b x y : Bool) : Int :=
  if x = a ∧ y = b then 1 else 0

theorem signed_pair_mixed (a b x y : Bool) :
    (gate2 a b x y - gate2 a b x (!y) - gate2 a b (!x) y +
      gate2 a b (!x) (!y)).natAbs = 1 := by
  cases a <;> cases b <;> cases x <;> cases y <;> decide

theorem steps_sum_bound (s : List Nat) (B : Nat)
    (h : ∀ x ∈ s, x ≤ B) : s.sum ≤ s.length * B := by
  induction s with
  | nil => simp
  | cons x s ih =>
    have hx := h x (by simp)
    have hi := ih (fun y hy => h y (by simp [hy]))
    simp only [List.sum_cons, List.length_cons, Nat.add_mul]
    omega

theorem exact_cover_budget (N B : Nat) (sizes : List Nat)
   (hc : N ≤ sizes.sum) (hs : ∀ x ∈ sizes, x ≤ B) :
   N ≤ sizes.length * B :=
  Nat.le_trans hc (steps_sum_bound sizes B hs)

-- Over the reals (or integers) the following identity underlies the
-- product bound for both sides of a balanced star.
theorem population_product (h a b : Int) :
    (h-a)*(h-b) = h*h - h*(a+b) + a*b := by
  simp [Int.mul_sub, Int.mul_add, Int.mul_comm]
  omega

theorem two_side_budget (h a b : Int) (ha : a ≤ h) (hb : b ≤ h) :
    h*(a+b) ≤ h*h + a*b := by
  have hh : 0 ≤ (h-a)*(h-b) := Int.mul_nonneg (by omega) (by omega)
  rw [population_product] at hh
  omega

#print axioms two_side_budget
#print axioms four_distinct
#print axioms other_zero
#print axioms no_left
#print axioms no_right
#print axioms signed_pair_mixed
#print axioms steps_sum_bound
#print axioms exact_cover_budget
#print axioms population_product
end ProductStarBarrier
