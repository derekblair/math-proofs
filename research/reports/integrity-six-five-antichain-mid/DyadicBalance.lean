import Mathlib

namespace DyadicBalance
open scoped BigOperators

/-- Truncating an exact prefix again at a weaker dyadic scale agrees
with truncating the original integer at that scale. -/
theorem aligned_floor (w s t : ℕ) (h : s ≤ t) :
    (w / 2^s) / 2^(t-s) = w / 2^t := by
  rw [Nat.div_div_eq_div_mul,← pow_add,Nat.add_sub_of_le h]

theorem individual_bounds (w d : ℕ) (hd : 0 < d) :
    (w/d)*d ≤ w ∧ w < (w/d+1)*d := by
  constructor
  · exact Nat.div_mul_le_self w d
  · have h := Nat.mod_lt w hd
    have hs := Nat.div_add_mod w d
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (w/d) d]
    omega

/-- Sum exact directional integer enclosures for a finite set of
chambers. A non-strict upper endpoint is sufficient for certification. -/
theorem sum_bounds {A : Type*} (S : Finset A) (w : A → ℕ) (d : ℕ) (hd : 0 < d) :
    (∑ i ∈ S, w i / d)*d ≤ ∑ i ∈ S, w i ∧
    (∑ i ∈ S, w i) ≤ ((∑ i ∈ S, w i / d)+S.card)*d := by
  classical
  constructor
  · rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => (individual_bounds (w i) d hd).1)
  · rw [Nat.add_mul,Finset.sum_mul]
    calc
      _ ≤ ∑ i ∈ S, ((w i/d+1)*d) :=
        Finset.sum_le_sum (fun i _ => (individual_bounds (w i) d hd).2.le)
      _ = _ := by simp [Nat.add_mul,Finset.sum_add_distrib]

/-- Certificate for the two inclusive thirds using exactly the outward
errors allowed by the code. No floating-point assumption is involved. -/
theorem certified {Z P z p d : ℕ}
    (hZ : z*d ≤ Z ∧ Z ≤ (z+120)*d)
    (hP : p*d ≤ P ∧ P ≤ (p+60)*d)
    (hl : z+120 ≤ 3*p) (hu : 3*(p+60) ≤ 2*z) :
    Z ≤ 3*P ∧ 3*P ≤ 2*Z := by
  constructor
  · calc
      Z ≤ (z+120)*d := hZ.2
      _ ≤ (3*p)*d := Nat.mul_le_mul_right _ hl
      _ = 3*(p*d) := by ring
      _ ≤ 3*P := Nat.mul_le_mul_left _ hP.1
  · calc
      3*P ≤ 3*((p+60)*d) := Nat.mul_le_mul_left _ hP.2
      _ = (3*(p+60))*d := by ring
      _ ≤ (2*z)*d := Nat.mul_le_mul_right _ hu
      _ = 2*(z*d) := by ring
      _ ≤ 2*Z := Nat.mul_le_mul_left _ hZ.1

#print axioms aligned_floor
#print axioms sum_bounds
#print axioms certified
end DyadicBalance
