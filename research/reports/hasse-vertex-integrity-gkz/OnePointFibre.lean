import Mathlib

open scoped BigOperators
open Finset

namespace OnePointFibre

/-- Saturation can add columns with heights above one. A positive
integral height still makes every occupancy less than p when the
fixed fibre height is less than p. -/
theorem occupancy_lt {ι : Type*} [Fintype ι] (height u : ι → ℕ)
    (positive : ∀ j, 1 ≤ height j) {b p : ℕ}
    (eq : ∑ j, height j * u j = b) (hp : b < p) (j : ι) :
    u j < p := by
  have h1 : u j ≤ height j * u j := by
    simpa using Nat.mul_le_mul_right (u j) (positive j)
  have h2 : height j * u j ≤ ∑ k, height k * u k :=
    Finset.single_le_sum (fun a _ => Nat.zero_le (height a * u a)) (Finset.mem_univ j)
  exact lt_of_le_of_lt (h1.trans h2) (eq ▸ hp)

theorem factorial_unit {ι : Type*} [Fintype ι] (height u : ι → ℕ)
    (positive : ∀ j, 1 ≤ height j) {b p : ℕ} [Fact p.Prime]
    (eq : ∑ j, height j * u j = b) (hp : b < p) (j : ι) :
    ((u j).factorial : ZMod p) ≠ 0 := by
  have h := occupancy_lt height u positive eq hp j
  intro hz
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
  exact (not_le_of_gt h) ((Fact.out : Nat.Prime p).dvd_factorial.mp hd)

/-- A bit-small choice beyond a coefficient bound misses every root
when the leading coefficient has norm at least one, as for integers. -/
theorem good_specialization {P : Polynomial ℚ} (hne : P ≠ 0)
    (B : NNReal) (hcoef : ∀ i, ‖P.coeff i‖₊ ≤ B)
    (hlead : 1 ≤ ‖P.leadingCoeff‖₊) {t : ℚ} (ht : B+1 ≤ ‖t‖₊) :
    P.eval t ≠ 0 := by
  intro hz
  have b : P.cauchyBound ≤ B+1 := by
    rw [Polynomial.cauchyBound]
    have hs : (Finset.range P.natDegree).sup (fun i ↦ ‖P.coeff i‖₊) ≤ B :=
      Finset.sup_le (fun i _ ↦ hcoef i)
    have hd :
        (Finset.range P.natDegree).sup (fun i ↦ ‖P.coeff i‖₊) / ‖P.leadingCoeff‖₊ ≤
          (Finset.range P.natDegree).sup (fun i ↦ ‖P.coeff i‖₊) := by
      exact div_le_self zero_le hlead
    exact add_le_add (hd.trans hs) le_rfl
  exact (not_lt_of_ge (b.trans ht))
    (Polynomial.IsRoot.norm_lt_cauchyBound hne hz)

/-- A p-divisible shift preserves each integer weight mod p. -/
theorem shift_cast {p : ℕ} (w t : ℤ) (ht : (t : ZMod p)=0) {e : ℕ}
    (he : e ≠ 0) : ((w+t^e : ℤ) : ZMod p) = (w : ZMod p) := by
  simp [ht, zero_pow he]

#print axioms occupancy_lt
#print axioms factorial_unit
#print axioms good_specialization
#print axioms shift_cast
end OnePointFibre
