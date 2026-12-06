import Mathlib
import LeonStarUnisolvence

namespace ConcreteStarForms

open Module
open scoped BigOperators

variable (K : Type*) [Field K]

/-- The degree-p exponent vectors are the finite Finsupp antidiagonal. -/
noncomputable def degreeExponentsEquiv (j p : ℕ) :
    {d : Fin (j+1) →₀ ℕ // d.degree = p} ≃
      ↥((Finset.univ : Finset (Fin (j+1))).finsuppAntidiag p) :=
  Equiv.subtypeEquivRight fun d => by
    simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]

/-- Homogeneous polynomials in j+1 variables of degree p have dimension
binomial(p+j,j), including j=0 and p=0. -/
theorem finrank_homogeneous (j p : ℕ) :
    Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin (j+1)) K p) =
      (p+j).choose j := by
  classical
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  let S := {d : Fin (j+1) →₀ ℕ | d.degree = p}
  let e : ↥S ≃ ↥((Finset.univ : Finset (Fin (j+1))).finsuppAntidiag p) :=
    degreeExponentsEquiv j p
  let : Fintype ↥S := Fintype.ofEquiv _ e.symm
  calc
    Module.finrank K (AddMonoidAlgebra.supported _ K S) =
        Module.finrank K (↥S →₀ K) :=
      (AddMonoidAlgebra.supportedEquivFinsupp (R := K) (S := K) S).finrank_eq
    _ = Fintype.card ↥S := Module.finrank_finsupp_self K
    _ = ((Finset.univ : Finset (Fin (j+1))).finsuppAntidiag p).card := by
      rw [Fintype.card_congr e, Fintype.card_coe]
    _ = (p+j).choose j := by
      rw [Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin]
      have h₁ : j+1+p-1 = p+j := by omega
      rw [h₁, Nat.choose_symm_add]

/-- The finite-dimensionality premise needed by the abstract module. -/
theorem finiteDimensional_homogeneous (j p : ℕ) :
    FiniteDimensional K (MvPolynomial.homogeneousSubmodule (Fin (j+1)) K p) :=
  (Submodule.fg_iff_finiteDimensional _).mp
    (MvPolynomial.homogeneousSubmodule_fg (σ := Fin (j+1)) (R := K) p)

abbrev Homogeneous (j p : ℕ) := MvPolynomial.homogeneousSubmodule (Fin (j+1)) K p

variable {K}
/-- Homogeneous degree-one form with coefficient vector `c`. -/
noncomputable def linearForm {j : ℕ} (c : Fin (j+1) → K) :
    MvPolynomial (Fin (j+1)) K :=
  ∑ r, MvPolynomial.C (c r) * MvPolynomial.X r

theorem linearForm_homogeneous {j : ℕ} (c : Fin (j+1) → K) :
    (linearForm c).IsHomogeneous 1 := by
  apply MvPolynomial.IsHomogeneous.sum
  intro r hr
  exact (MvPolynomial.isHomogeneous_X K r).C_mul (c r)

@[simp] theorem eval_linearForm {j : ℕ} (c w : Fin (j+1) → K) :
    MvPolynomial.eval w (linearForm c) = ∑ r, c r * w r := by
  simp [linearForm]

variable {α : Type*} [DecidableEq α]

/-- The complementary product at each j-subset is homogeneous of the
required complementary degree. -/
noncomputable def starPoly {j p : ℕ} (U : Finset α) (hU : U.card = p+j)
    (L : α → MvPolynomial (Fin (j+1)) K)
    (hL : ∀ a ∈ U, (L a).IsHomogeneous 1) (I : ↥(U.powersetCard j)) :
    Homogeneous K j p := by
  refine ⟨∏ a ∈ U \ I.val, L a, ?_⟩
  have hJ := Finset.mem_powersetCard.mp I.prop
  have hcard : (U \ I.val).card = p := by
    rw [Finset.card_sdiff_of_subset hJ.1, hU, hJ.2]
    omega
  apply (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
  have q := MvPolynomial.IsHomogeneous.prod (U \ I.val) L (fun _ => 1)
    (fun a ha => hL a (Finset.mem_sdiff.mp ha).1)
  simpa [hcard] using q

/-- Evaluation of homogeneous forms is a linear map given by polynomial evaluation. -/
noncomputable def evalLinear {j p : ℕ} (w : Fin (j+1) → K) :
    Homogeneous K j p →ₗ[K] K :=
  (MvPolynomial.aeval w).toLinearMap.comp (Homogeneous K j p).subtype

@[simp] theorem evalLinear_apply {j p : ℕ} (w : Fin (j+1) → K)
    (f : Homogeneous K j p) :
    evalLinear w f = MvPolynomial.eval w f.val := rfl

/-- Evaluation of the complementary construction is the product of evaluations. -/
theorem evalLinear_starPoly {j p : ℕ} (U : Finset α) (hU : U.card = p+j)
    (L : α → MvPolynomial (Fin (j+1)) K)
    (hL : ∀ a ∈ U, (L a).IsHomogeneous 1) (I : ↥(U.powersetCard j))
    (w : Fin (j+1) → K) :
    evalLinear w (starPoly U hU L hL I) =
      ∏ a ∈ U \ I.val, MvPolynomial.eval w (L a) := by
  change (MvPolynomial.eval w) (∏ a ∈ U \ I.val, L a) =
    ∏ a ∈ U \ I.val, MvPolynomial.eval w (L a)
  exact map_prod (MvPolynomial.eval w) _ _

/-- For declared evaluation points at which exactly the indexed forms vanish,
evaluation on all homogeneous p-forms is injective. -/
theorem starEval_injective {j p : ℕ} (U : Finset α) (hU : U.card = p+j)
    (L : α → MvPolynomial (Fin (j+1)) K)
    (hL : ∀ a ∈ U, (L a).IsHomogeneous 1)
    (w : ↥(U.powersetCard j) → Fin (j+1) → K)
    (hzero : ∀ I a, a ∈ I.val → MvPolynomial.eval (w I) (L a) = 0)
    (hnz : ∀ I a, a ∈ U \ I.val → MvPolynomial.eval (w I) (L a) ≠ 0) :
    Function.Injective (fun f : Homogeneous K j p => fun I => MvPolynomial.eval (w I) f.val) := by
  classical
  let := finiteDimensional_homogeneous K j p
  change Function.Injective (fun f I => evalLinear (w I) f)
  apply LeonStarUnisolvence.starProducts_eval_injective
    (fun I => evalLinear (w I)) (starPoly U hU L hL) U Subtype.val
    (fun I a => MvPolynomial.eval (w I) (L a))
  · exact Subtype.val_injective
  · intro I
    exact (Finset.mem_powersetCard.mp I.prop).1
  · intro I J
    exact (Finset.mem_powersetCard.mp I.prop).2.trans
      (Finset.mem_powersetCard.mp J.prop).2.symm
  · exact hzero
  · exact hnz
  · intro I J
    exact evalLinear_starPoly U hU L hL J (w I)
  · rw [finrank_homogeneous, Fintype.card_coe, Finset.card_powersetCard, hU]

/-- Actual homogeneous complementary star polynomials form a basis. -/
theorem starBasis_exists {j p : ℕ} (U : Finset α) (hU : U.card = p+j)
    (L : α → MvPolynomial (Fin (j+1)) K)
    (hL : ∀ a ∈ U, (L a).IsHomogeneous 1)
    (w : ↥(U.powersetCard j) → Fin (j+1) → K)
    (hzero : ∀ I a, a ∈ I.val → MvPolynomial.eval (w I) (L a) = 0)
    (hnz : ∀ I a, a ∈ U \ I.val → MvPolynomial.eval (w I) (L a) ≠ 0) :
    ∃ B : Basis ↥(U.powersetCard j) K (Homogeneous K j p),
      ∀ I, B I = starPoly U hU L hL I := by
  classical
  let := finiteDimensional_homogeneous K j p
  let d : ↥(U.powersetCard j) → K :=
    fun I => ∏ a ∈ U \ I.val, MvPolynomial.eval (w I) (L a)
  obtain ⟨hd, hstar⟩ := LeonStarUnisolvence.starProducts_diagonal
    (ι := ↥(U.powersetCard j)) U Subtype.val
    (fun I a => MvPolynomial.eval (w I) (L a)) Subtype.val_injective
    (fun I => (Finset.mem_powersetCard.mp I.prop).1)
    (fun I J => (Finset.mem_powersetCard.mp I.prop).2.trans
      (Finset.mem_powersetCard.mp J.prop).2.symm)
    hzero hnz
  have he (I J) : evalLinear (w I) (starPoly U hU L hL J) =
      if I = J then d I else 0 :=
    (evalLinear_starPoly U hU L hL J (w I)).trans (hstar I J)
  have hdim : Module.finrank K (Homogeneous K j p) =
      Fintype.card ↥(U.powersetCard j) := by
    rw [finrank_homogeneous, Fintype.card_coe, Finset.card_powersetCard, hU]
  exact ⟨LeonStarUnisolvence.diagonalBasis (fun I => evalLinear (w I))
    (starPoly U hU L hL) d hd he hdim,
    LeonStarUnisolvence.diagonalBasis_apply (fun I => evalLinear (w I))
      (starPoly U hU L hL) d hd he hdim⟩

section AffineChart
variable {j : ℕ}

/-- Append an outside row and a column of ones to the chosen coefficient
minor. Rows and columns are indexed with the new coordinate last. -/
def stackedAug (D : Matrix (Fin j) (Fin j) K) (c : Fin j → K) :
    Matrix (Fin (j+1)) (Fin (j+1)) K :=
  fun r => Fin.snoc (Fin.lastCases c (fun r' => D r') r) 1

/-- The homogeneous form `ζ · c - τ` in `j+1` variables. -/
noncomputable def affineLinearForm (c : Fin j → K) :
    MvPolynomial (Fin (j+1)) K := linearForm (Fin.snoc c (-1))

@[simp] theorem eval_affineLinearForm (c z : Fin j → K) :
    MvPolynomial.eval (Fin.snoc z 1) (affineLinearForm c) = (∑ r, c r * z r)-1 := by
  rw [affineLinearForm, eval_linearForm, Fin.sum_univ_castSucc]
  simp [sub_eq_add_neg]

/-- Evaluate in the chart with homogenizing coordinate 1.  The selected forms
vanish at `z = D⁻¹·1`, and each nonsingular augmented minor forces its
outside form to evaluate nonzero there. -/
theorem affineChart_at_inverse (D : Matrix (Fin j) (Fin j) K) (hD : D.det ≠ 0)
    (c : Fin j → K) (hc : (stackedAug D c).det ≠ 0) :
    let z := D⁻¹ |>.mulVec 1
    (∀ r, MvPolynomial.eval (Fin.snoc z 1) (affineLinearForm (D r)) = 0) ∧
      MvPolynomial.eval (Fin.snoc z 1) (affineLinearForm c) ≠ 0 := by
  dsimp only
  let z := D⁻¹ |>.mulVec 1
  have hz : D.mulVec z = 1 := by
    change D.mulVec (D⁻¹ |>.mulVec 1) = 1
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hD),
      Matrix.one_mulVec]
  have hrow (r : Fin j) :
      MvPolynomial.eval (Fin.snoc z 1) (affineLinearForm (D r)) = 0 := by
    rw [eval_affineLinearForm, sub_eq_zero]
    exact congrFun hz r
  refine ⟨hrow, ?_⟩
  intro hc0
  have hker : (stackedAug D c).mulVec (Fin.snoc z (-1)) = 0 := by
    funext r
    refine Fin.lastCases ?_ (fun r' => ?_) r
    · have hlast := hc0
      rw [eval_affineLinearForm] at hlast
      unfold Matrix.mulVec dotProduct
      rw [Fin.sum_univ_castSucc]
      simpa [stackedAug, sub_eq_add_neg] using hlast
    · have hh := hrow r'
      rw [eval_affineLinearForm] at hh
      unfold Matrix.mulVec dotProduct
      rw [Fin.sum_univ_castSucc]
      simpa [stackedAug, sub_eq_add_neg] using hh
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero hc hker
  have hn : (-1 : K) = 0 := by simpa using congrFun h0 (Fin.last j)
  exact (neg_ne_zero.mpr one_ne_zero) hn

/-- Use the canonical enumeration of any actual selected j-subset. -/
noncomputable def starMinor (U : Finset α) (C : α → Fin j → K)
    (I : ↥(U.powersetCard j)) : Matrix (Fin j) (Fin j) K :=
  fun r k => C (((Finset.equivFinOfCardEq
    (Finset.mem_powersetCard.mp I.prop).2).symm r).val) k

noncomputable def chartPoint (U : Finset α) (C : α → Fin j → K)
    (I : ↥(U.powersetCard j)) : Fin (j+1) → K :=
  Fin.snoc ((starMinor U C I)⁻¹ |>.mulVec 1) 1

/-- Declared unaugmented and augmented nonzero minors supply both evaluation
hypotheses of actual star-configuration unisolvence. -/
theorem chartPoint_vanishing (U : Finset α) (C : α → Fin j → K)
    (hD : ∀ I, (starMinor U C I).det ≠ 0)
    (hAug : ∀ I a, a ∈ U \ I.val → (stackedAug (starMinor U C I) (C a)).det ≠ 0) :
    (∀ I a, a ∈ I.val →
      MvPolynomial.eval (chartPoint U C I) (affineLinearForm (C a)) = 0) ∧
    (∀ I a, a ∈ U \ I.val →
      MvPolynomial.eval (chartPoint U C I) (affineLinearForm (C a)) ≠ 0) := by
  constructor
  · intro I a ha
    let e := Finset.equivFinOfCardEq (Finset.mem_powersetCard.mp I.prop).2
    let r : Fin j := e ⟨a, ha⟩
    have hr : (starMinor U C I) r = C a := by
      change C ((e.symm (e ⟨a, ha⟩)).val) = C a
      rw [Equiv.symm_apply_apply]
    unfold chartPoint
    rw [← hr]
    let D := starMinor U C I
    have hZ : D.mulVec (D⁻¹ |>.mulVec 1) = 1 := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hD I)),
        Matrix.one_mulVec]
    rw [eval_affineLinearForm, sub_eq_zero]
    exact congrFun hZ r
  · intro I a ha
    exact (affineChart_at_inverse (starMinor U C I) (hD I) (C a)
      (hAug I a ha)).2

/-- Fully concrete unisolvence from nonzero coefficient minors; no separate
generic-existence premise for the evaluation points is required. -/
theorem chartStarEval_injective {p : ℕ} (U : Finset α) (hU : U.card = p+j)
    (C : α → Fin j → K)
    (hD : ∀ I, (starMinor U C I).det ≠ 0)
    (hAug : ∀ I a, a ∈ U \ I.val → (stackedAug (starMinor U C I) (C a)).det ≠ 0) :
    Function.Injective (fun f : Homogeneous K j p =>
      fun I => MvPolynomial.eval (chartPoint U C I) f.val) := by
  obtain ⟨hzero, hnz⟩ := chartPoint_vanishing U C hD hAug
  exact starEval_injective U hU (fun a => affineLinearForm (C a))
    (fun a _ => linearForm_homogeneous _) (chartPoint U C) hzero hnz
end AffineChart

#print axioms degreeExponentsEquiv
#print axioms finrank_homogeneous
#print axioms finiteDimensional_homogeneous
#print axioms starPoly
#print axioms evalLinear_starPoly
#print axioms starEval_injective
#print axioms linearForm_homogeneous
#print axioms eval_linearForm
#print axioms starBasis_exists
#print axioms affineChart_at_inverse
#print axioms chartPoint_vanishing
#print axioms chartStarEval_injective
end ConcreteStarForms
