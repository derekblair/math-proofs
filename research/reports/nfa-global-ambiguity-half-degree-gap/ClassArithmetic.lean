import Mathlib

namespace ClassArithmetic
open Finset

theorem choose_zero_by_averaging {ι : Type*} (s : Finset ι) (weights : ι → ℕ)
    (h : (∑ i ∈ s, weights i) < s.card) :
    ∃ i ∈ s, weights i = 0 := by
  classical
  by_contra hh
  push Not at hh
  have hle : ∀ i ∈ s, (1:ℕ) ≤ weights i := by
    intro i hi
    exact Nat.one_le_iff_ne_zero.mpr (hh i hi)
  have hc : s.card ≤ ∑ i ∈ s, weights i := by
    simpa using (sum_le_sum hle)
  omega

theorem class_bound {ι : Type*} (s : Finset ι) (weights : ι → ℕ)
    (D d C : ℕ) (hd : 1 ≤ d) (hs : s.card ≤ d*D^(d-1))
    (h : ∀ i ∈ s, weights i ≤ C*D^d) :
    (∑ i ∈ s, weights i) ≤ d*C*D^(2*d-1) := by
  calc
    _ ≤ ∑ _i ∈ s, C*D^d := sum_le_sum h
    _ = s.card*(C*D^d) := by simp
    _ ≤ (d*D^(d-1))*(C*D^d) := Nat.mul_le_mul_right _ hs
    _ = d*C*D^(2*d-1) := by
      have he : 2*d-1=(d-1)+d := by omega
      rw [he, pow_add]
      ring

#print axioms choose_zero_by_averaging
#print axioms class_bound
end ClassArithmetic
