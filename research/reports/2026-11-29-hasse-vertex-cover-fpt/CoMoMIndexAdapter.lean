import CoMoMLocalSupport
import CoMoMDualMatrixKernel
import CoMoMGlobalKernel

namespace CoMoMIndexAdapter
set_option linter.unusedSectionVars false

open CoMoMDuality CoMoMContraction CoMoMSectorMatrix CoMoMLocalSupport
open CoMoMSectorIndices CoMoMDualMatrixKernel ConcreteStarForms
open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The chosen coordinate order for exactly the current support. -/
noncomputable def localOrder (T : Finset ι) : ↥T ≃ Fin T.card :=
  Finset.equivFin T

/-- Read a Fin-indexed vector in the original support coordinates. -/
noncomputable def unpack (T : Finset ι) {R : Type*} (a : Fin T.card → R) : ↥T → R :=
  a ∘ localOrder T

/-- A vector's local degree is unchanged by identifying the coordinates. -/
theorem deg_unpack (T : Finset ι) (a : Fin T.card → ℕ) :
    deg (unpack T a) = ∑ i, a i :=
  (localOrder T).sum_comp a

/-- Coefficients of the local stations, in the declared Fin order. -/
noncomputable def localCoefficients (D : κ → ι → ℚ) (T : Finset ι) :
    κ → Fin T.card → ℚ :=
  fun k i => D k ((localOrder T).symm i : ι)

@[simp] theorem unpack_localCoefficients (D : κ → ι → ℚ) (T : Finset ι) (k : κ) :
    unpack T (localCoefficients D T k) = fun i : ↥T => D k i := by
  funext i
  simp [unpack, localCoefficients]

/-- A positive coordinate cut's homogeneous exponent vectors are exactly
the local degree-layer entries already used by the recurrence. -/
noncomputable def localDegreeEquiv (T : Finset ι) (p : ℕ) :
    DegreeIndex T.card p ≃ ↥(layer (Finset.univ : Finset ↥T) p) where
  toFun a := ⟨unpack T a.val, (memLayer _ _ _).mpr
    ⟨(deg_unpack T a.val).trans ((Finsupp.degree_eq_sum a.val).symm.trans a.prop),
      Finset.subset_univ _⟩⟩
  invFun a := ⟨Finsupp.equivFunOnFinite.symm (a.val ∘ (localOrder T).symm), by
    rw [Finsupp.degree_eq_sum]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    exact ((localOrder T).symm.sum_comp a.val).trans ((memLayer _ _ _).mp a.prop).1⟩
  left_inv a := by
    apply Subtype.ext
    apply Finsupp.ext
    intro i
    simp [unpack]
  right_inv a := by
    apply Subtype.ext
    funext i
    simp [unpack]

/-- Reindex a sum over degree witnesses as the original finite layer sum. -/
theorem sum_localDegree (T : Finset ι) (p : ℕ) (g : (↥T → ℕ) → ℚ) :
    (∑ a : DegreeIndex T.card p, g (unpack T a.val)) =
      ∑ b ∈ layer (Finset.univ : Finset ↥T) p, g b := by
  classical
  simpa only [Finset.sum_coe_sort] using
    (Fintype.sum_equiv (localDegreeEquiv T p)
      (fun a => g (unpack T a.val)) (fun b => g b.val) (fun _ => rfl))

/-- Renumbering every coordinate by one equivalence preserves the shift coefficient,
including its inequality and degree tests. -/
theorem shiftCoeff_reindex {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B)
    (D : B → ℚ) (a b : B → ℕ) (q : ℕ) :
    shiftCoeff (D ∘ e) (a ∘ e) (b ∘ e) q = shiftCoeff D a b q := by
  classical
  have hle : b ∘ e ≤ a ∘ e ↔ b ≤ a := by
    constructor
    · intro h i
      simpa [Function.comp_def] using h (e.symm i)
    · intro h i
      exact h (e i)
  have hdegree : (∑ i, ((a ∘ e) i - (b ∘ e) i)) = ∑ i, (a i - b i) :=
    e.sum_comp (fun i => a i-b i)
  have hp : (∏ i, (D ∘ e) i ^ ((a ∘ e) i - (b ∘ e) i)) =
      ∏ i, D i ^ (a i - b i) :=
    e.prod_comp (fun i => D i ^ (a i-b i))
  have hc : chooseProd (a ∘ e) (b ∘ e) = chooseProd a b :=
    e.prod_comp (fun i => (a i).choose (b i))
  simp only [shiftCoeff, hle, hdegree, hp, hc]

/-- The old exponent and last exponent of a row retain total degree in
the original local coordinates. -/
theorem localTarget_degree (T : Finset ι) {p : ℕ}
    (a : DegreeIndex (T.card+1) p) :
    deg (unpack T (oldExponent a)) + lastExponent a = p := by
  rw [deg_unpack]
  exact (splitExponent T.card p a).prop

/-- Absorb the station multiplier in the unknown vector of the primal matrix. -/
noncomputable def localInput (T : Finset ι) (p : ℕ)
    (m : κ → ℚ) (H : κ → (↥T → ℕ) → ℚ) :
    Source ↥(Finset.univ : Finset κ) T.card p → ℚ :=
  fun u => m u.1.val * H u.1.val (unpack T u.2.val)

/-- Actual CoMoM shift row of the concrete local primal matrix. -/
theorem localPrimal_row (D : κ → ι → ℚ) (T : Finset ι) (p : ℕ)
    (m : κ → ℚ) (H : κ → (↥T → ℕ) → ℚ) (a : Target T.card p) :
    (primalMatrix (Finset.univ : Finset κ) (localCoefficients D T)).mulVec
      (localInput T p m H) a =
    ∑ k, m k * D k ((localOrder T).symm a.1 : ι) *
      (∑ b ∈ layer (Finset.univ : Finset ↥T) p,
        shiftCoeff (fun i : ↥T => D k i) b
          (unpack T (oldExponent a.2)) (lastExponent a.2) * H k b) := by
  classical
  simp only [Matrix.mulVec, dotProduct, primalMatrix, localInput, Fintype.sum_prod_type]
  -- The outer station subtype is the coercion of Finset.univ.
  have hs :
      (∑ k ∈ (Finset.univ : Finset κ), m k * D k ((localOrder T).symm a.1 : ι) *
        (∑ b ∈ layer (Finset.univ : Finset ↥T) p,
          shiftCoeff (fun i : ↥T => D k i) b
            (unpack T (oldExponent a.2)) (lastExponent a.2) * H k b)) =
      ∑ k : ↥(Finset.univ : Finset κ), m k.val * D k.val ((localOrder T).symm a.1 : ι) *
        (∑ b ∈ layer (Finset.univ : Finset ↥T) p,
          shiftCoeff (fun i : ↥T => D k.val i) b
            (unpack T (oldExponent a.2)) (lastExponent a.2) * H k.val b) :=
    (Finset.sum_coe_sort _ _).symm
  rw [hs]
  apply Finset.sum_congr rfl
  intro k _
  rw [← sum_localDegree T p, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  have hk := shiftCoeff_reindex (localOrder T) (localCoefficients D T k.val)
    (b.val : Fin T.card → ℕ) (oldExponent a.2) (lastExponent a.2)
  change shiftCoeff (unpack T (localCoefficients D T k.val)) (unpack T b.val)
    (unpack T (oldExponent a.2)) (lastExponent a.2) = _ at hk
  rw [unpack_localCoefficients] at hk
  rw [hk, localCoefficients]
  ring

/-- The declared local minors for the station matrix on support T. -/
def LocalMinors [DecidableEq κ] (D : κ → ι → ℚ) (T : Finset ι) : Prop :=
  (∀ I, (starMinor (Finset.univ : Finset κ) (localCoefficients D T) I).det ≠ 0) ∧
  (∀ I k, k ∈ (Finset.univ : Finset κ) \ I.val →
    (stackedAug (starMinor (Finset.univ : Finset κ) (localCoefficients D T) I)
      (localCoefficients D T k)).det ≠ 0)

/-- Solving all actual local shift rows kills the original degree-p tensor. -/
theorem localShift_kernel_zero [DecidableEq κ]
    (D : κ → ι → ℚ) (T : Finset ι) (p : ℕ) (hT : T.Nonempty)
    (hk : Fintype.card κ = p+T.card) (hmnr : LocalMinors D T)
    (m : κ → ℚ) (hm : ∀ k, m k ≠ 0) (H : κ → (↥T → ℕ) → ℚ)
    (hrow : ∀ (r : ↥T) a q, deg a + q = p →
      ∑ k, m k * D k r *
        (∑ b ∈ layer (Finset.univ : Finset ↥T) p,
          shiftCoeff (fun i : ↥T => D k i) b a q * H k b) = 0) :
    ∀ k b, deg b = p → H k b = 0 := by
  have hinj := primalMatrix_injective (p := p) (Finset.univ : Finset κ)
    (by simpa using hk) (Finset.card_pos.mpr hT) (localCoefficients D T) hmnr.1 hmnr.2
  have hzero : (primalMatrix (Finset.univ : Finset κ) (localCoefficients D T)).mulVec
      (localInput T p m H) = 0 := by
    funext a
    rw [localPrimal_row]
    exact hrow ((localOrder T).symm a.1) (unpack T (oldExponent a.2))
      (lastExponent a.2) (localTarget_degree T a.2)
  have hz : localInput T p m H = 0 := hinj (hzero.trans (Matrix.mulVec_zero _).symm)
  intro k b hb
  let b' : ↥(layer (Finset.univ : Finset ↥T) p) :=
    ⟨b, (memLayer _ _ _).mpr ⟨hb, Finset.subset_univ _⟩⟩
  let a := (localDegreeEquiv T p).symm b'
  have hba : unpack T a.val = b := congrArg Subtype.val ((localDegreeEquiv T p).apply_symm_apply b')
  have hk' := congrFun hz (⟨k, Finset.mem_univ _⟩, a)
  change m k * H k (unpack T a.val) = 0 at hk'
  rw [hba] at hk'
  exact (mul_eq_zero.mp hk').resolve_left (hm k)

/-- The checked primal matrix supplies the previously abstract sector
oracle at every nonempty support of the given size. -/
theorem sectorKernel_at_stationCard [DecidableEq κ]
    (D : κ → ι → ℚ) (m : κ → ℚ) (hm : ∀ k, m k ≠ 0)
    (hminor : ∀ T : Finset ι, T.Nonempty → T.card ≤ Fintype.card κ → LocalMinors D T) :
    CoMoMGlobalKernel.SectorKernel D m (Fintype.card κ) := by
  intro T hne hsize H hrow
  exact localShift_kernel_zero D T (Fintype.card κ - T.card) hne
    (by omega) (hminor T hne hsize) m hm H hrow

/-- The actual homogeneous CoMoM recurrence has zero truncated kernel
when all local minors are nonzero and all station weights are nonzero. -/
theorem globalKernel_zero [DecidableEq κ]
    (D : κ → ι → ℚ) (m : κ → ℚ) (f : κ → State ι)
    (hm : ∀ k, m k ≠ 0)
    (hminor : ∀ T : Finset ι, T.Nonempty → T.card ≤ Fintype.card κ → LocalMinors D T)
    (ce : ∀ k a, deg a < Fintype.card κ → f k a = ∑ r, D k r * f k (a+e r))
    (pc : ∀ a r, deg a < Fintype.card κ →
      (∑ k, m k * D k r * f k (a+e r)) = 0) :
    ∀ k a, deg a ≤ Fintype.card κ → f k a = 0 :=
  CoMoMGlobalKernel.kernelZeroAtStationCard D m f ce pc
    (sectorKernel_at_stationCard D m hm hminor)

#print axioms shiftCoeff_reindex
#print axioms localDegreeEquiv
#print axioms localPrimal_row
#print axioms localShift_kernel_zero
#print axioms sectorKernel_at_stationCard
#print axioms globalKernel_zero
end CoMoMIndexAdapter
