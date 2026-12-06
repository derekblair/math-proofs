import ConcreteStarForms

namespace ConcreteStarDualKernel

open ConcreteStarForms
open scoped BigOperators

variable {K : Type*} [Field K]
variable {j p : ℕ}

/-- Substitute the station's affine-cone equation `τ = C · ζ` into an
actual multivariate polynomial, retaining the first j variables. -/
noncomputable def restrictStation (C : Fin j → K) :
    MvPolynomial (Fin (j+1)) K →ₐ[K] MvPolynomial (Fin j) K :=
  MvPolynomial.aeval
    (Fin.snoc MvPolynomial.X (∑ r, MvPolynomial.C (C r) * MvPolynomial.X r))

/-- Evaluation after restriction is evaluation at the embedded point of the
station hyperplane. -/
theorem eval_restrictStation (C z : Fin j → K) (P : MvPolynomial (Fin (j+1)) K) :
    MvPolynomial.eval z (restrictStation C P) =
      MvPolynomial.eval (Fin.snoc z (∑ r, C r * z r)) P := by
  let f : Fin (j+1) → MvPolynomial (Fin j) K :=
    Fin.snoc MvPolynomial.X (∑ r, MvPolynomial.C (C r) * MvPolynomial.X r)
  change (MvPolynomial.aeval z) ((MvPolynomial.aeval f) P) =
    (MvPolynomial.aeval (Fin.snoc z (∑ r, C r * z r))) P
  rw [MvPolynomial.comp_aeval_apply]
  have hw : (fun i => (MvPolynomial.aeval z : MvPolynomial (Fin j) K →ₐ[K] K) (f i)) =
      Fin.snoc z (∑ r, C r * z r) := by
    funext i
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> simp [f]
  rw [hw]

/-- Contract the vector of forms with the station's coefficient row. -/
noncomputable def stationContraction (C : Fin j → K)
    (F : Fin j → Homogeneous K j p) : MvPolynomial (Fin (j+1)) K :=
  ∑ r, MvPolynomial.C (C r) * (F r).val

@[simp] theorem eval_stationContraction (C : Fin j → K)
    (F : Fin j → Homogeneous K j p) (w : Fin (j+1) → K) :
    MvPolynomial.eval w (stationContraction C F) =
      ∑ r, C r * MvPolynomial.eval w (F r).val := by
  simp [stationContraction]

/-- A vanishing station restriction enforces the corresponding row equation
at any chart point of that station with homogenizing coordinate 1. -/
theorem stationRow_zero (C z : Fin j → K) (F : Fin j → Homogeneous K j p)
    (hz : (∑ r, C r * z r) = 1)
    (h : restrictStation C (stationContraction C F) = 0) :
    (∑ r, C r * MvPolynomial.eval (Fin.snoc z 1) (F r).val) = 0 := by
  have hh := congrArg (MvPolynomial.eval z) h
  rw [eval_restrictStation, hz, eval_stationContraction, map_zero] at hh
  exact hh

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
/-- All selected station rows, at an associated chart point, form exactly
the square layer of the station dual equations. -/
theorem stationLayer_zero (U : Finset α) (C : α → Fin j → K)
    (hD : ∀ I, (starMinor U C I).det ≠ 0)
    (F : Fin j → Homogeneous K j p)
    (hR : ∀ a ∈ U, restrictStation (C a) (stationContraction (C a) F) = 0)
    (I : ↥(U.powersetCard j)) :
    (starMinor U C I).mulVec (fun r => MvPolynomial.eval (chartPoint U C I) (F r).val) = 0 := by
  funext r
  let idx := (Finset.equivFinOfCardEq (Finset.mem_powersetCard.mp I.prop).2).symm r
  have hidx : idx.val ∈ U := (Finset.mem_powersetCard.mp I.prop).1 idx.prop
  let z := (starMinor U C I)⁻¹ |>.mulVec 1
  have hz : (starMinor U C I).mulVec z = 1 := by
    dsimp only [z]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hD I)),
      Matrix.one_mulVec]
  have hz0 : (∑ r', C idx.val r' * z r') = 1 := congrFun hz r
  change (∑ r', C idx.val r' * MvPolynomial.eval (Fin.snoc z 1) (F r').val) = 0
  exact stationRow_zero (C idx.val) z F hz0 (hR idx.val hidx)

/-- Actual station restrictions detect all vectors of homogeneous forms.
The linear maps are over any field; the supplied determinant assumptions
are precisely the concrete chart hypotheses. -/
theorem stationDualKernel_zero (U : Finset α) (hU : U.card = p+j)
    (C : α → Fin j → K)
    (hD : ∀ I, (starMinor U C I).det ≠ 0)
    (hAug : ∀ I a, a ∈ U \ I.val → (stackedAug (starMinor U C I) (C a)).det ≠ 0)
    (F : Fin j → Homogeneous K j p)
    (hR : ∀ a ∈ U, restrictStation (C a) (stationContraction (C a) F) = 0) :
    F = 0 := by
  have hev := chartStarEval_injective U hU C hD hAug
  have hpoint (I : ↥(U.powersetCard j)) :
      (fun r => MvPolynomial.eval (chartPoint U C I) (F r).val) = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero (hD I) (stationLayer_zero U C hD F hR I)
  funext r
  apply hev
  funext I
  simpa using congrFun (hpoint I) r

#print axioms eval_restrictStation
#print axioms eval_stationContraction
#print axioms stationRow_zero
#print axioms stationLayer_zero
#print axioms stationDualKernel_zero
end ConcreteStarDualKernel
