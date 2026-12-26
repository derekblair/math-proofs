import Lean
namespace TailExchange
theorem exchange_bound (x y common r : Nat)
    (hx : x ≤ r * common) (hy : common ≤ y) : x ≤ r*y :=
  Nat.le_trans hx (Nat.mul_le_mul_left r hy)
theorem exchange_cap (D c m d : Nat) (h : c+m+d ≤ D) :
    d+1 ≤ D+1-c-m := by omega
theorem scaled_negative (w p R : Int) (hw : 0 ≤ w) (hp : 0 ≤ p)
    (hr : w ≤ R*p) (z : Int) :
    (if z < 0 then R*z else 0)*p ≤ z*w := by
  split <;> rename_i hz
  · have h := Int.mul_le_mul_of_nonpos_left (Int.le_of_lt hz) hr
    simpa [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc] using h
  · have hzz : 0 ≤ z := by omega
    simpa using Int.mul_nonneg hzz hw
def childBound (p : Int) : List (Int × Int × Int) → Int
  | [] => 0
  | (_w,R,z)::xs => (if z < 0 then R*z else 0)*p + childBound p xs
def childValue : List (Int × Int × Int) → Int
  | [] => 0
  | (w,_R,z)::xs => z*w + childValue xs
theorem children_bound (p : Int) (hp : 0 ≤ p) (xs : List (Int × Int × Int))
    (h : ∀ x ∈ xs, 0 ≤ x.1 ∧ x.1 ≤ x.2.1*p) :
    childBound p xs ≤ childValue xs := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    obtain ⟨w,R,z⟩ := x
    have hx := h (w,R,z) (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    exact Int.add_le_add (scaled_negative w p R hx.1 hp hx.2 z) ht
#print axioms exchange_bound
#print axioms exchange_cap
#print axioms scaled_negative
#print axioms children_bound
end TailExchange
