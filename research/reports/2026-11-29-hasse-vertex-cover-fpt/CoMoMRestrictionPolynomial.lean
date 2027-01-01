import CoMoMDuality
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Rename

open scoped BigOperators
open Finsupp MvPolynomial

namespace CoMoMDuality

variable {ι : Type*} [Fintype ι]

/-- After substituting the final variable by the indicated linear form, the
coefficient in a single original monomial is the explicit restriction entry. -/
theorem restrictMonomialCoeff (D : ι → ℚ) (a b : ι →₀ ℕ) (j : ℕ) :
    (monomial b (1 : ℚ) * (∑ i, D i • X i : MvPolynomial ι ℚ) ^ j).coeff a =
      restrictCoeff D b j a := by
  classical
  rw [MvPolynomial.coeff_monomial_mul']
  have hs : (a - b).support ⊆ Finset.univ := Finset.subset_univ _
  rw [MvPolynomial.coeff_linearCombination_X_pow_of_fintype]
  unfold restrictCoeff
  simp only [one_mul]
  rw [Finsupp.sum_of_support_subset _ hs _ (by simp),
      Finsupp.prod_of_support_subset _ hs _ (by simp),
      ← Finsupp.multinomial_of_support_subset hs]
  simp only [Finsupp.tsub_apply]
  by_cases h : b ≤ a
  · have hp : (b : ι → ℕ) ≤ (a : ι → ℕ) := fun i => h i
    by_cases hj : (∑ i, (a i - b i)) = j <;> simp [h, hp, hj]
    left
    congr 1
  · have hp : ¬ (b : ι → ℕ) ≤ (a : ι → ℕ) := fun z => h (fun i => z i)
    simp [h, hp]

/-- The genuine evaluation homomorphism leaves the old variables in place
and substitutes the linear form for the new variable. -/
noncomputable def restrictionHom (D : ι → ℚ) :
    MvPolynomial (Option ι) ℚ →+* MvPolynomial ι ℚ :=
  eval₂Hom C (fun | Option.some i => X i | Option.none => ∑ i, D i • X i)

theorem evalRestrictMonomialCoeff (D : ι → ℚ) (a b : ι →₀ ℕ) (j : ℕ) :
    (restrictionHom D (rename Option.some (monomial b (1 : ℚ)) * X none ^ j)).coeff a =
       restrictCoeff D b j a := by
  unfold restrictionHom
  rw [map_mul, map_pow, eval₂Hom_X', eval₂Hom_rename]
  change (eval₂ (MvPolynomial.C : ℚ →+* MvPolynomial ι ℚ) X (monomial b 1) *
      (∑ i, D i • X i : MvPolynomial ι ℚ) ^ j).coeff a = _
  rw [eval₂_eta, restrictMonomialCoeff]

theorem evalRestrictFiniteCoeff {T : Type*} [Fintype T]
    (D : ι → ℚ) (a : ι →₀ ℕ) (b : T → ι →₀ ℕ) (j : T → ℕ) (v : T → ℚ) :
    (restrictionHom D (∑ t, C (v t) *
          (rename Option.some (monomial (b t) (1 : ℚ)) * X none ^ j t))).coeff a =
       ∑ t, v t * restrictCoeff D (b t) (j t) a := by
  classical
  simp only [map_sum, map_mul, coeff_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have hC : restrictionHom D (C (v t)) = C (v t) := by simp [restrictionHom]
  rw [hC, coeff_C_mul]
  simpa only [map_mul] using congrArg (fun x : ℚ => v t * x)
    (evalRestrictMonomialCoeff D a (b t) (j t))

end CoMoMDuality

#print axioms CoMoMDuality.restrictMonomialCoeff

#print axioms CoMoMDuality.evalRestrictMonomialCoeff

#print axioms CoMoMDuality.evalRestrictFiniteCoeff
