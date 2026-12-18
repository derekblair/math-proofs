import Mathlib

open scoped BigOperators

namespace ExtensionFibre

/-- The low-height argument applies in every field of characteristic p,
not just the prime field. -/
theorem factorial_nonzero {ι K : Type*} [Fintype ι] [Field K]
    {p : ℕ} [Fact p.Prime] [CharP K p] (h u : ι → ℕ)
    (pos : ∀ j, 1 ≤ h j) {b : ℕ}
    (eq : ∑ j, h j*u j = b) (hb : b < p) (j : ι) :
    ((u j).factorial : K) ≠ 0 := by
  have mono : u j ≤ h j * u j := by
    simpa using Nat.mul_le_mul_right (u j) (pos j)
  have total : h j*u j ≤ ∑ i, h i*u i :=
    Finset.single_le_sum (fun i _ ↦ Nat.zero_le (h i*u i)) (Finset.mem_univ j)
  have nlt : u j < p := lt_of_le_of_lt (mono.trans total) (eq ▸ hb)
  intro z
  exact (not_le_of_gt nlt) ((Fact.out : Nat.Prime p).dvd_factorial.mp
    ((CharP.cast_eq_zero_iff K p _).mp z))

theorem p_divisible_shift {K : Type*} [CommRing K]
    {p : ℕ} [CharP K p] (w : K) (t e : ℕ) (he : e ≠ 0) :
    w + (((p*t : ℕ) : K))^e = w := by
  simp [Nat.cast_mul, zero_pow he]

/-- For scalar specializations, a nonzero coordinate evaluation is
enough to certify that the entire vector polynomial is nonzero. -/
theorem scalar_coordinate_witness {ι : Type*} (A : ℕ → ι → ℚ)
    (n : ℕ) (t : ℚ) {j : ι}
    (ne : (∑ m ∈ Finset.range n, A m j*t^m) ≠ 0) :
    (∑ m ∈ Finset.range n, fun k ↦ A m k*t^m) ≠ (0 : ι → ℚ) := by
  intro eq
  apply ne
  have h := congrArg (fun f : ι → ℚ ↦ f j) eq
  simpa only [Finset.sum_apply, Pi.zero_apply] using h

#print axioms factorial_nonzero
#print axioms p_divisible_shift
#print axioms scalar_coordinate_witness
end ExtensionFibre
