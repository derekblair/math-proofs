import ConcreteStarDualKernel
import CoMoMSectorIndices
import CoMoMRestrictionPolynomial

namespace CoMoMDualMatrixKernel

open ConcreteStarDualKernel ConcreteStarForms CoMoMSectorIndices
open scoped BigOperators

variable {j p : ℕ}
local notation "Poly" n => MvPolynomial (Fin n) ℚ

/-- The old-variable exponent vector of a full degree-p index. -/
noncomputable def oldExponent (a : DegreeIndex (j+1) p) : Fin j →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ((splitExponent j p a).val.1)

def lastExponent (a : DegreeIndex (j+1) p) : ℕ := a.val (Fin.last j)

@[simp] theorem oldExponent_apply (a : DegreeIndex (j+1) p) (r : Fin j) :
    oldExponent a r = a.val r.castSucc := rfl

theorem exponent_decompose (a : DegreeIndex (j+1) p) :
    a.val = (oldExponent a).mapDomain Fin.castSucc +
      Finsupp.single (Fin.last j) (lastExponent a) := by
  change a.val = Finsupp.mapDomain (Fin.castSuccEmb : Fin j ↪ Fin (j+1)) (oldExponent a) + _
  rw [← Finsupp.embDomain_eq_mapDomain]
  apply Finsupp.ext
  intro i
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · have hlast : Fin.last j ∉ Set.range (Fin.castSuccEmb : Fin j ↪ Fin (j+1)) := by
      rintro ⟨r, hr⟩
      exact Fin.castSucc_ne_last r hr
    simp [Finsupp.embDomain_of_notMem_range _ _ _ hlast, lastExponent]
  · change a.val i'.castSucc =
      ((oldExponent a).embDomain Fin.castSuccEmb) (Fin.castSuccEmb i') +
        (Finsupp.single (Fin.last j) (lastExponent a)) i'.castSucc
    rw [Finsupp.embDomain_apply_self, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i'),
      add_zero, oldExponent_apply]

/-- The exact matrix coefficient of one actual Fin-indexed restriction. -/
theorem coeff_restrictMonomial (D : Fin j → ℚ)
    (a : DegreeIndex (j+1) p) (b : Fin j →₀ ℕ) :
    (restrictStation D (MvPolynomial.monomial a.val (1 : ℚ))).coeff b =
      CoMoMDuality.restrictCoeff D (oldExponent a) (lastExponent a) b := by
  have hshape : (MvPolynomial.monomial a.val 1 : Poly (j+1)) =
      MvPolynomial.rename Fin.castSucc (MvPolynomial.monomial (oldExponent a) 1) *
        MvPolynomial.X (Fin.last j) ^ lastExponent a := by
    rw [MvPolynomial.rename_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, ← exponent_decompose a]
  rw [hshape, map_mul, map_pow]
  unfold restrictStation
  rw [MvPolynomial.aeval_rename, MvPolynomial.aeval_X]
  have hh : (Fin.snoc MvPolynomial.X
    (∑ r, MvPolynomial.C (D r) * MvPolynomial.X r) : Fin (j+1) → Poly j) ∘ Fin.castSucc =
      MvPolynomial.X := by
    funext r
    simp
  rw [hh, MvPolynomial.aeval_X_left_apply, Fin.snoc_last]
  simp only [← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
  exact CoMoMDuality.restrictMonomialCoeff D b (oldExponent a) (lastExponent a)

@[simp] theorem restrict_C (D : Fin j → ℚ) (v : ℚ) :
    restrictStation D (MvPolynomial.C v) = MvPolynomial.C v := by
  simp [restrictStation, MvPolynomial.algebraMap_eq]

theorem coeff_restrictMonomial_scalar (D : Fin j → ℚ)
    (a : DegreeIndex (j+1) p) (b : Fin j →₀ ℕ) (v : ℚ) :
    (restrictStation D (MvPolynomial.monomial a.val v)).coeff b =
      v * CoMoMDuality.restrictCoeff D (oldExponent a) (lastExponent a) b := by
  have hh : (MvPolynomial.monomial a.val v : Poly (j+1)) =
      MvPolynomial.C v * MvPolynomial.monomial a.val 1 := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [hh, map_mul, restrict_C, MvPolynomial.coeff_C_mul, coeff_restrictMonomial]

/-- Assemble the station-dual homogeneous forms from their full array. -/
noncomputable def coeffForms (v : Target j p → ℚ) (r : Fin j) : Homogeneous ℚ j p :=
  ⟨∑ a : DegreeIndex (j+1) p, MvPolynomial.monomial a.val (v (r,a)), by
    apply (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
    apply MvPolynomial.IsHomogeneous.sum
    intro a _
    exact MvPolynomial.isHomogeneous_monomial _ a.prop⟩

@[simp] theorem coeff_coeffForms (v : Target j p → ℚ) (r : Fin j)
    (a : DegreeIndex (j+1) p) :
    ((coeffForms v r).val).coeff a.val = v (r,a) := by
  classical
  simp only [coeffForms, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ h
    have hb : b.val ≠ a.val := fun he => h (Subtype.ext he)
    simp [hb]
  · simp

/-- Off-degree entries of a restricted degree-p monomial are zero. -/
theorem outside_degree_entry (D : Fin j → ℚ)
    (a : DegreeIndex (j+1) p) (b : Fin j →₀ ℕ) (hb : b.degree ≠ p) :
    CoMoMDuality.restrictCoeff D (oldExponent a) (lastExponent a) b = 0 := by
  classical
  unfold CoMoMDuality.restrictCoeff
  split_ifs with h
  · exfalso
    have hp := (splitExponent j p a).prop
    change (∑ r : Fin j, oldExponent a r) + lastExponent a = p at hp
    apply hb
    rw [Finsupp.degree_eq_sum, ← hp, ← h.2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [Nat.add_comm]
    exact (Nat.sub_add_cancel (h.1 r)).symm
  · rfl

variable {α : Type*}

/-- The actual sector restriction matrix, with station and degree indices. -/
noncomputable def dualMatrix (U : Finset α) (C : α → Fin j → ℚ) :
    Matrix (Source ↥U j p) (Target j p) ℚ :=
  fun u a => C u.1.val a.1 *
    CoMoMDuality.restrictCoeff (C u.1.val) (oldExponent a.2) (lastExponent a.2) u.2.val

/-- Explicit polynomial coefficient for every old-variable index. -/
theorem coeff_restrictedForms (v : Target j p → ℚ)
    (D : Fin j → ℚ) (b : Fin j →₀ ℕ) :
    (restrictStation D (stationContraction D (coeffForms v))).coeff b =
      ∑ a : Target j p, (D a.1 *
        CoMoMDuality.restrictCoeff D (oldExponent a.2) (lastExponent a.2) b) * v a := by
  classical
  simp only [stationContraction, coeffForms, map_sum, map_mul, restrict_C,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, coeff_restrictMonomial_scalar]
  rw [Fintype.sum_prod_type]
  simp only
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-- The degree-p slice of the actual restriction is exactly a row of Bv. -/
theorem coeff_restrictedForms_eq_mulVec (U : Finset α)
    (C : α → Fin j → ℚ) (v : Target j p → ℚ) (u : Source ↥U j p) :
    (restrictStation (C u.1.val)
      (stationContraction (C u.1.val) (coeffForms v))).coeff u.2.val =
      (dualMatrix U C).mulVec v u :=
  coeff_restrictedForms v (C u.1.val) u.2.val

/-- The concrete station dual coefficient matrix has trivial kernel. -/
theorem dualMatrix_kernel_zero [DecidableEq α]
    (U : Finset α) (hU : U.card = p+j) (C : α → Fin j → ℚ)
    (hD : ∀ I, (starMinor U C I).det ≠ 0)
    (hAug : ∀ I a, a ∈ U \ I.val → (stackedAug (starMinor U C I) (C a)).det ≠ 0)
    (v : Target j p → ℚ) (hv : (dualMatrix U C).mulVec v = 0) :
    v = 0 := by
  classical
  have hR (a : α) (ha : a ∈ U) :
      restrictStation (C a) (stationContraction (C a) (coeffForms v)) = 0 := by
    apply MvPolynomial.ext
    intro b
    have hz : (0 : Poly j).coeff b = 0 := by simp
    rw [hz]
    by_cases hb : b.degree = p
    · exact (coeff_restrictedForms_eq_mulVec U C v (⟨a,ha⟩,⟨b,hb⟩)).trans
        (congrFun hv (⟨a,ha⟩,⟨b,hb⟩))
    · rw [coeff_restrictedForms]
      simp [outside_degree_entry _ _ _ hb]
  have hF := stationDualKernel_zero U hU C hD hAug (coeffForms v) hR
  funext a
  have hr := congrArg (fun F : Homogeneous ℚ j p => F.val.coeff a.2.val)
    (congrFun hF a.1)
  simpa using hr

theorem dualMatrix_injective [DecidableEq α]
    (U : Finset α) (hU : U.card = p+j) (C : α → Fin j → ℚ)
    (hD : ∀ I, (starMinor U C I).det ≠ 0)
    (hAug : ∀ I a, a ∈ U \ I.val → (stackedAug (starMinor U C I) (C a)).det ≠ 0) :
    Function.Injective (dualMatrix U C : Matrix (Source ↥U j p) (Target j p) ℚ).mulVec := by
  intro v w hw
  apply sub_eq_zero.mp
  apply dualMatrix_kernel_zero U hU C hD hAug
  rw [Matrix.mulVec_sub, hw, sub_self]

/-- The actual sector shift matrix paired with the restriction matrix. -/
noncomputable def primalMatrix (U : Finset α) (C : α → Fin j → ℚ) :
    Matrix (Target j p) (Source ↥U j p) ℚ :=
  fun a u => C u.1.val a.1 *
    CoMoMDuality.shiftCoeff (C u.1.val) u.2.val (oldExponent a.2) (lastExponent a.2)

theorem pairingWeight_ne_zero {ι : Type*} [Fintype ι] (a : ι → ℕ) :
    (CoMoMDuality.weight a : ℚ) ≠ 0 := by
  have hn : CoMoMDuality.weight a ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero (a i)
  exact_mod_cast hn

/-- The concrete shift matrix is injective under the same declared
minor hypotheses, using its actual weighted adjoint. -/
theorem primalMatrix_injective [DecidableEq α]
    (U : Finset α) (hU : U.card = p+j) (hj : 0 < j) (C : α → Fin j → ℚ)
    (hD : ∀ I, (starMinor U C I).det ≠ 0)
    (hAug : ∀ I a, a ∈ U \ I.val → (stackedAug (starMinor U C I) (C a)).det ≠ 0) :
    Function.Injective (primalMatrix U C : Matrix (Target j p) (Source ↥U j p) ℚ).mulVec := by
  let wa : Source ↥U j p → ℚ := fun u => CoMoMDuality.weight (u.2.val : Fin j → ℕ)
  let wb : Target j p → ℚ := fun a =>
    (CoMoMDuality.weight ((oldExponent a.2) : Fin j → ℕ) : ℚ) *
      ((lastExponent a.2).factorial : ℚ)
  apply sectorPrimalInjectiveOfAdjoint j p hj (by simpa using hU)
    (primalMatrix U C) (dualMatrix U C) wa wb
  · intro u
    exact pairingWeight_ne_zero (u.2.val : Fin j → ℕ)
  · intro a
    apply mul_ne_zero (pairingWeight_ne_zero ((oldExponent a.2) : Fin j → ℕ))
    exact_mod_cast Nat.factorial_ne_zero (lastExponent a.2)
  · intro u a
    exact CoMoMDuality.stationEntryAdjoint (C u.1.val) (C u.1.val a.1)
      (u.2.val : Fin j → ℕ) ((oldExponent a.2) : Fin j → ℕ) (lastExponent a.2)
  · exact dualMatrix_injective U hU C hD hAug

/-- In the equal-size sector, the shift matrix is an isomorphism on
coefficient arrays (stated as bijectivity of its multiplier map). -/
theorem primalMatrix_bijective [DecidableEq α]
    (U : Finset α) (hU : U.card = p+j) (hj : 0 < j) (C : α → Fin j → ℚ)
    (hD : ∀ I, (starMinor U C I).det ≠ 0)
    (hAug : ∀ I a, a ∈ U \ I.val → (stackedAug (starMinor U C I) (C a)).det ≠ 0) :
    Function.Bijective (primalMatrix U C : Matrix (Target j p) (Source ↥U j p) ℚ).mulVec := by
  have hdim : Module.finrank ℚ (Source ↥U j p → ℚ) =
      Module.finrank ℚ (Target j p → ℚ) := by
    simp only [Module.finrank_fintype_fun_eq_card]
    exact sectorIndex_card j p hj (by simpa using hU)
  have hi := primalMatrix_injective U hU hj C hD hAug
  refine ⟨hi, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := (primalMatrix U C).mulVecLin)).mp hi

#print axioms exponent_decompose
#print axioms coeff_restrictMonomial
#print axioms coeff_coeffForms
#print axioms outside_degree_entry
#print axioms coeff_restrictedForms_eq_mulVec
#print axioms dualMatrix_kernel_zero
#print axioms dualMatrix_injective
#print axioms pairingWeight_ne_zero
#print axioms primalMatrix_injective
#print axioms primalMatrix_bijective

end CoMoMDualMatrixKernel
