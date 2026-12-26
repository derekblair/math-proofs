import Mathlib

namespace PrefixShortening
open Finset

/-- Equal support plus a fixed representative's coordinate bound. -/
theorem uniform_prefix_bound {ι : Type*} (v u : ι → ℕ) (K : ℕ)
    (hs : ∀ i, u i = 0 ↔ v i = 0) (hK : ∀ i, u i ≤ K) :
    ∀ i, u i ≤ K * v i := by
  intro i
  by_cases h : v i = 0
  · simp [h, (hs i).mpr h]
  · calc
      u i ≤ K := hK i
      _ = K * 1 := by simp
      _ ≤ K * v i := Nat.mul_le_mul_left K (by omega)

/-- A fixed suffix uses nonnegative weights and preserves the bound. -/
theorem suffix_bound {ι : Type*} (s : Finset ι) (v u t : ι → ℕ) (K : ℕ)
    (h : ∀ i ∈ s, u i ≤ K * v i) :
    (∑ i ∈ s, u i * t i) ≤ K * ∑ i ∈ s, v i * t i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i hi =>
    (Nat.mul_le_mul_right (t i) (h i hi)).trans_eq (mul_assoc K (v i) (t i)))

theorem suffix_zero_iff {ι : Type*} (s : Finset ι) (v u t : ι → ℕ)
    (hs : ∀ i ∈ s, u i = 0 ↔ v i = 0) :
    (∑ i ∈ s, u i * t i) = 0 ↔ (∑ i ∈ s, v i * t i) = 0 := by
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _), mul_eq_zero]
  constructor
  · intro h i hi
    simpa only [hs i hi] using h i hi
  · intro h i hi
    rw [hs i hi]
    exact h i hi

#print axioms uniform_prefix_bound
#print axioms suffix_bound
#print axioms suffix_zero_iff
end PrefixShortening
