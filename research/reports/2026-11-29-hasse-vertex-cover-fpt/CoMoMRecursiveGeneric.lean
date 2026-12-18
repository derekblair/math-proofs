import CoMoMRecursiveEvaluator
import CoMoMCoefficientGrowth

open scoped Polynomial BigOperators

namespace CoMoMRecursiveGeneric

open CoMoMRecursiveEvaluator CoMoMActualStep CoMoMGenericMinors CoMoMIndexAdapter
open CoMoMParameterDegree VertexCoverMoments CoMoMCoefficientGrowth

set_option linter.unusedSectionVars false

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- Multiplying the exceptional polynomials of exactly the nested inactive
prefixes checked by the actual evaluator. -/
noncomputable def recursiveBad : (n : ℕ) →
    (K → Alphabet n → ℚ) → (K → Alphabet n → ℚ) → ℚ[X]
  | 0, _, _ => 1
  | n+1, D, B =>
    minorProduct (inactiveD D) (inactiveD B) * recursiveBad n (inactiveD D) (inactiveD B)

theorem recursiveBad_nonzero (x : K → ℕ) (hx : Function.Injective x)
    (n : ℕ) (D : K → Alphabet n → ℚ) (d : Alphabet n → ℕ)
    (hd : Function.Injective d) :
    recursiveBad n D (integerMatrix x d) ≠ 0 := by
  induction n with
  | zero => simp [recursiveBad]
  | succ n ih =>
    let d' : Alphabet n → ℕ := fun z => d (Sum.inl z)
    have hd' : Function.Injective d' := fun i j h => Sum.inl.inj (hd h)
    change minorProduct (inactiveD D) (integerMatrix x d') *
      recursiveBad n (inactiveD D) (integerMatrix x d') ≠ 0
    exact mul_ne_zero (integerPerturbationNonzero _ x d' hx hd')
      (ih (inactiveD D) d' hd')

theorem recursiveBad_good (n : ℕ) (D B : K → Alphabet n → ℚ) (t : ℚ)
    (hg : (recursiveBad n D B).eval t ≠ 0) : Admissible n (perturb D B t) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    change ((minorProduct (inactiveD D) (inactiveD B) *
      recursiveBad n (inactiveD D) (inactiveD B)).eval t) ≠ 0 at hg
    rw [Polynomial.eval_mul, mul_ne_zero_iff] at hg
    change (∀ T : Finset (Alphabet n), T.Nonempty → T.card ≤ Fintype.card K →
      LocalMinors (perturb (inactiveD D) (inactiveD B) t) T) ∧
      Admissible n (perturb (inactiveD D) (inactiveD B) t)
    constructor
    · intro T _ _
      exact (minorProduct_eval_iff _ _ t).mp hg.1 T
    · exact ih _ _ hg.2

theorem cardAlphabet (n : ℕ) : Fintype.card (Alphabet n) = n := by
  induction n with
  | zero => change Fintype.card Empty = 0; simp
  | succ n ih =>
    change Fintype.card (Alphabet n ⊕ Unit) = n+1
    simp [ih]

theorem degreeBound_mono (a b M : ℕ) (h : a ≤ b) : degreeBound a M ≤ degreeBound b M := by
  unfold degreeBound
  gcongr

theorem recursiveBad_degree (n : ℕ) (D B : K → Alphabet n → ℚ) :
    (recursiveBad n D B).natDegree ≤ n * degreeBound n (Fintype.card K) := by
  induction n with
  | zero => simp [recursiveBad]
  | succ n ih =>
    unfold recursiveBad
    refine Polynomial.natDegree_mul_le.trans ?_
    have ha := minorProduct_degree (inactiveD D) (inactiveD B)
    rw [cardAlphabet] at ha
    refine (Nat.add_le_add ha (ih (inactiveD D) (inactiveD B))).trans ?_
    rw [Nat.succ_mul, add_comm]
    have hh := degreeBound_mono n (n+1) (Fintype.card K) (Nat.le_succ n)
    exact Nat.add_le_add (Nat.mul_le_mul_left n hh) hh

/-- A good value for this single parameter-only exceptional polynomial
certifies the actual nested calls, not merely an isolated top-level solve. -/
theorem evaluate_good_exact (n : ℕ) (D B : K → Alphabet n → ℚ) (t : ℚ)
    (hg : (recursiveBad n D B).eval t ≠ 0)
    (m : K → ℕ) (hm : ∀ k, m k ≠ 0) (p : Alphabet n →₀ ℤ) :
    evaluate n (perturb D B t) m p = signedG (perturb D B t) m p :=
  evaluate_exact n _ (recursiveBad_good n D B t hg) m hm p

noncomputable def recursiveGoodSamples (n : ℕ) (D B : K → Alphabet n → ℚ) (N : ℕ) :
    Finset ℚ := by
  classical
  exact (ExactPerturbation.grid (N+1+n*degreeBound n (Fintype.card K))).filter
    (fun t => (recursiveBad n D B).eval t ≠ 0)

theorem recursiveGoodSamples_enough (n : ℕ) (D B : K → Alphabet n → ℚ)
    (N : ℕ) (hb : recursiveBad n D B ≠ 0) :
    N+1 ≤ (recursiveGoodSamples n D B N).card := by
  classical
  have hs := ExactPerturbation.enough_good _ hb N
  refine hs.trans (Finset.card_le_card ?_)
  unfold recursiveGoodSamples
  exact Finset.filter_subset_filter _ (gridMono
    (Nat.add_le_add_left (recursiveBad_degree n D B) (N+1)))

theorem recursiveGoodSample_properties (n : ℕ) (D B : K → Alphabet n → ℚ)
    (N : ℕ) (t : ℚ) (ht : t ∈ recursiveGoodSamples n D B N) :
    0 < t ∧ Admissible n (perturb D B t) := by
  classical
  unfold recursiveGoodSamples at ht
  have hm := Finset.mem_filter.mp ht
  exact ⟨ExactPerturbation.grid_pos hm.1, recursiveBad_good n D B t hm.2⟩

theorem signedCoefficientPolynomial (n : ℕ) (D B : K → Alphabet n → ℚ)
    (m : K → ℕ) (p : Alphabet n →₀ ℤ) :
    ∃ P : ℚ[X], P.natDegree ≤ populationDegree (natPop p) ∧
      ∀ t, P.eval t = signedG (perturb D B t) m p := by
  by_cases h : ∀ j, 0 ≤ p j
  · obtain ⟨P, hd, ev⟩ := existsCoefficientPolynomial D B m (natPop p)
    exact ⟨P, hd, fun t => (ev t).trans (signedG_at_nonneg _ _ _ h).symm⟩
  · push Not at h
    obtain ⟨j, hj⟩ := h
    exact ⟨0, by simp, fun t => by simp [signedG_negative _ _ _ hj]⟩

/-- Interpolating the actual recursive evaluator on its certified grid
recovers the exact unperturbed signed population coefficient. -/
theorem interpolateRecursiveEvaluator (n : ℕ) (D B : K → Alphabet n → ℚ)
    (hb : recursiveBad n D B ≠ 0) (m : K → ℕ) (hm : ∀ k, m k ≠ 0)
    (p : Alphabet n →₀ ℤ) :
    (Lagrange.interpolate
      (recursiveGoodSamples n D B (populationDegree (natPop p))) id
      (fun t => evaluate n (perturb D B t) m p)).eval 0 = signedG D m p := by
  obtain ⟨P, hP, ev⟩ := signedCoefficientPolynomial n D B m p
  let N := populationDegree (natPop p)
  let s := recursiveGoodSamples n D B N
  have hcon :
      Lagrange.interpolate s id (fun t => evaluate n (perturb D B t) m p) =
        Lagrange.interpolate s id (fun t => P.eval t) := by
    apply Lagrange.interpolate_eq_of_values_eq_on
    intro t ht
    exact (evaluate_exact n _ (recursiveGoodSample_properties n D B N t ht).2 m hm p).trans
      (ev t).symm
  change (Lagrange.interpolate s id (fun t => evaluate n (perturb D B t) m p)).eval 0 = _
  rw [hcon, ExactPerturbation.lagrange_recovers P s N hP
    (recursiveGoodSamples_enough n D B N hb), ev]
  congr 1
  funext k j
  simp [perturb]

/-- Fully specified perturbation, with no determinant oracle hypothesis
on the original input coefficients. -/
theorem interpolateIntegerPerturbedEvaluator (n : ℕ) (D : K → Alphabet n → ℚ)
    (x : K → ℕ) (d : Alphabet n → ℕ) (hx : Function.Injective x) (hd : Function.Injective d)
    (m : K → ℕ) (hm : ∀ k, m k ≠ 0) (p : Alphabet n →₀ ℤ) :
    (Lagrange.interpolate
      (recursiveGoodSamples n D (integerMatrix x d) (populationDegree (natPop p))) id
      (fun t => evaluate n (perturb D (integerMatrix x d) t) m p)).eval 0 = signedG D m p :=
  interpolateRecursiveEvaluator n D _ (recursiveBad_nonzero x hx n D d hd) m hm p

end CoMoMRecursiveGeneric

#print axioms CoMoMRecursiveGeneric.recursiveBad_nonzero
#print axioms CoMoMRecursiveGeneric.recursiveBad_good
#print axioms CoMoMRecursiveGeneric.recursiveBad_degree
#print axioms CoMoMRecursiveGeneric.evaluate_good_exact

#print axioms CoMoMRecursiveGeneric.recursiveGoodSamples_enough
#print axioms CoMoMRecursiveGeneric.interpolateRecursiveEvaluator

#print axioms CoMoMRecursiveGeneric.interpolateIntegerPerturbedEvaluator
