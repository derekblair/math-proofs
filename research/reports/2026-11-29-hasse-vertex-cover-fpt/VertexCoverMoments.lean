import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.Tactic.LinearCombination
set_option linter.unusedSectionVars false

open scoped BigOperators
open Finsupp MvPowerSeries

namespace VertexCoverMoments

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

abbrev Series (ι : Type*) := MvPowerSeries ι ℚ

noncomputable def linear (D : κ → ι → ℚ) (k : κ) : Series ι :=
  ∑ j, C (D k j) * X j

noncomputable def factor (D : κ → ι → ℚ) (k : κ) : Series ι :=
  (1 - linear D k)⁻¹

noncomputable def moments (D : κ → ι → ℚ) (m : κ → ℕ) : Series ι :=
  ∏ k, factor D k ^ m k

def bump (m : κ → ℕ) (k : κ) : κ → ℕ := Function.update m k (m k + 1)

theorem linDeriv (D : κ → ι → ℚ) (k : κ) (r : ι) :
    pderiv r (linear D k) = C (D k r) := by
  rw [linear, map_sum]
  rw [Finset.sum_eq_single r]
  · simp [Derivation.leibniz, smul_eq_mul]
  · intro j hj hne
    simp [Derivation.leibniz, smul_eq_mul, pderiv_X_of_ne hne]
  · simp

theorem factorDeriv (D : κ → ι → ℚ) (k : κ) (r : ι) :
    pderiv r (factor D k) = C (D k r) * factor D k ^ 2 := by
  unfold factor
  rw [pderiv_inv', map_sub, pderiv_one, linDeriv]
  ring

theorem timesFactor (D : κ → ι → ℚ) (m : κ → ℕ) (k : κ) :
    moments D (bump m k) = factor D k * moments D m := by
  unfold moments bump
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase _ (fun i => factor D i ^ m i) (Finset.mem_univ k)]
  simp only [Function.update_self, pow_succ]
  have he : (∏ j ∈ Finset.univ.erase k, factor D j ^ Function.update m k (m k + 1) j) =
      ∏ j ∈ Finset.univ.erase k, factor D j ^ m j := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [he]
  ring

theorem ceSeries (D : κ → ι → ℚ) (m : κ → ℕ) (k : κ) :
    moments D (bump m k) = moments D m + linear D k * moments D (bump m k) := by
  have h : (1 - linear D k) * factor D k = 1 := by
    rw [mul_comm]
    apply MvPowerSeries.inv_mul_cancel
    simp [linear]
  have h' := congrArg (fun v : Series ι => v * moments D m) h
  rw [timesFactor]
  linear_combination h'

theorem factorPowDeriv (D : κ → ι → ℚ) (k : κ) (r : ι) (a : ℕ) :
    pderiv r (factor D k ^ a) = C ((a : ℚ) * D k r) * factor D k * factor D k ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, Derivation.leibniz, ih, factorDeriv]
    simp only [smul_eq_mul, Nat.cast_succ, add_mul, one_mul, map_add]
    ring

theorem prodDeriv (D : κ → ι → ℚ) (m : κ → ℕ) (r : ι) (s : Finset κ) :
    pderiv r (∏ k ∈ s, factor D k ^ m k) =
      (∑ k ∈ s, C ((m k : ℚ) * D k r) * factor D k) *
         ∏ k ∈ s, factor D k ^ m k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hn ih =>
    rw [Finset.prod_insert hn, Finset.sum_insert hn, Derivation.leibniz, ih, factorPowDeriv]
    simp only [smul_eq_mul]
    ring

theorem pcSeries (D : κ → ι → ℚ) (m : κ → ℕ) (r : ι) :
    pderiv r (moments D m) = ∑ k, C ((m k : ℚ) * D k r) * moments D (bump m k) := by
  conv_lhs => unfold moments
  rw [prodDeriv, Finset.sum_mul]
  simp only [timesFactor, mul_assoc]
  rfl

noncomputable def G (D : κ → ι → ℚ) (m : κ → ℕ) (n : ι →₀ ℕ) : ℚ :=
  coeff n (moments D m)

noncomputable def prev (D : κ → ι → ℚ) (m : κ → ℕ) (n : ι →₀ ℕ) (j : ι) : ℚ :=
  if single j 1 ≤ n then G D m (n - single j 1) else 0

/-- Convolution equation, with zero for the term with a negative population. -/
theorem ceCoeff (D : κ → ι → ℚ) (m : κ → ℕ) (k : κ) (n : ι →₀ ℕ) :
    G D (bump m k) n = G D m n + ∑ j, D k j * prev D (bump m k) n j := by
  classical
  unfold G
  rw [ceSeries D m k]
  simp only [map_add, linear, Finset.sum_mul, map_sum, mul_assoc, coeff_C_mul,
    X, coeff_monomial_mul, one_mul, prev, G, mul_ite, mul_zero]

theorem pcCoeffSucc (D : κ → ι → ℚ) (m : κ → ℕ) (r : ι) (n : ι →₀ ℕ) :
    G D m (n + single r 1) * ((n r : ℚ) + 1) =
      ∑ k, ((m k : ℚ) * D k r) * G D (bump m k) n := by
  have h := congrArg (fun f : Series ι => coeff n f) (pcSeries D m r)
  simpa only [coeff_pderiv, map_sum, coeff_C_mul, G, Nat.cast_succ, Nat.cast_add, Nat.cast_one] using h

theorem pcCoeff (D : κ → ι → ℚ) (m : κ → ℕ) (r : ι) (n : ι →₀ ℕ) :
    G D m n * (n r : ℚ) = ∑ k, ((m k : ℚ) * D k r) * prev D (bump m k) n r := by
  by_cases h : single r 1 ≤ n
  · simp only [prev, ite_eq_left h]
    have eq : n - single r 1 + single r 1 = n := tsub_add_cancel_of_le h
    have hv := congrArg (fun a : ι →₀ ℕ => (a r : ℚ)) eq
    simp only [Finsupp.add_apply, single_eq_same, Nat.cast_add, Nat.cast_one] at hv
    rw [← hv]
    exact (pcCoeffSucc D m r (n - single r 1)) |> (fun z => by
      rwa [eq] at z)
  · have hz : n r = 0 := by
      by_contra hn
      apply h
      intro i
      by_cases hi : i = r
      · subst i
        simp only [single_eq_same]
        omega
      · simp [single_eq_of_ne hi]
    simp [prev, h, hz]

theorem gZero (D : κ → ι → ℚ) (m : κ → ℕ) : G D m 0 = 1 := by
  rw [G, coeff_zero_eq_constantCoeff_apply, moments, map_prod]
  apply Finset.prod_eq_one
  intro k hk
  rw [map_pow, factor, constantCoeff_inv]
  simp [linear]

theorem prev_zero (D : κ → ι → ℚ) (m : κ → ℕ) (n : ι →₀ ℕ) (r : ι)
    (hz : n r = 0) : prev D m n r = 0 := by
  have h : ¬ single r 1 ≤ n := by
    intro hh
    have hh' := hh r
    simp [hz] at hh'
  simp [prev, h]

/-- Coefficient at a signed population, extended by zero outside the nonnegative orthant. -/
noncomputable def signedG (D : κ → ι → ℚ) (m : κ → ℕ) (n : ι →₀ ℤ) : ℚ :=
  if ∀ j, 0 ≤ n j then G D m (n.mapRange Int.toNat rfl) else 0

theorem signedG_negative (D : κ → ι → ℚ) (m : κ → ℕ) (n : ι →₀ ℤ) {j : ι}
    (hj : n j < 0) : signedG D m n = 0 := by
  apply ite_eq_right
  exact fun h => (not_le_of_gt hj) (h j)

theorem signedG_decrement_negative (D : κ → ι → ℚ) (m : κ → ℕ)
    (n : ι →₀ ℤ) {j : ι} (hj : n j < 0) (r : ι) :
    signedG D m (n - single r 1) = 0 := by
  apply signedG_negative D m _ (j := j)
  simp only [Finsupp.sub_apply]
  by_cases h : j = r
  · subst j
    simp only [single_eq_same]
    omega
  · simpa [single_eq_of_ne h] using hj

/-- The convolution and population equations remain valid on negative populations,
where all involved coefficients vanish. -/
theorem signedNegativeRecurrences (D : κ → ι → ℚ) (m : κ → ℕ)
    (n : ι →₀ ℤ) {j : ι} (hj : n j < 0) (k : κ) (r : ι) :
    (signedG D (bump m k) n =
       signedG D m n + ∑ c, D k c * signedG D (bump m k) (n - single c 1)) ∧
    (signedG D m n * (n r : ℚ) =
       ∑ t, ((m t : ℚ) * D t r) * signedG D (bump m t) (n - single r 1)) := by
  simp [signedG_negative _ _ _ hj, signedG_decrement_negative _ _ _ hj]

end VertexCoverMoments

#print axioms VertexCoverMoments.ceCoeff
#print axioms VertexCoverMoments.pcCoeff

#print axioms VertexCoverMoments.gZero
#print axioms VertexCoverMoments.prev_zero

#print axioms VertexCoverMoments.signedNegativeRecurrences
