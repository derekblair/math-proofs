import VertexCoverMoments
import CoMoMGenericMinors
import CoMoMParameterDegree

open scoped BigOperators Polynomial

namespace CoMoMCoefficientGrowth

open VertexCoverMoments CoMoMGenericMinors Finsupp
set_option linter.unusedSectionVars false

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def populationDegree (n : ι →₀ ℕ) : ℕ := ∑ i, n i

theorem degreeAdd (a b : ι →₀ ℕ) :
    populationDegree (a+b) = populationDegree a + populationDegree b := by
  simp [populationDegree, Finset.sum_add_distrib, Finsupp.add_apply]

theorem degreeSingle (r : ι) : populationDegree (single r 1) = 1 := by
  simp [populationDegree]

theorem predecessorDegree (n : ι →₀ ℕ) (r : ι) (h : single r 1 ≤ n) :
    populationDegree (n-single r 1) + 1 = populationDegree n := by
  have hsum : n-single r 1+single r 1 = n := tsub_add_cancel_of_le h
  simpa only [degreeAdd, degreeSingle] using congrArg populationDegree hsum

theorem decrementMultiplicity (m : κ → ℕ) (k : κ) (hk : m k ≠ 0) :
    let m' := Function.update m k (m k-1)
    bump m' k = m ∧ (∑ i, m' i) < ∑ i, m i := by
  dsimp only
  constructor
  · ext i
    by_cases h : i = k
    · subst i
      simp only [bump, Function.update_self]
      omega
    · simp [bump, Function.update_of_ne h]
  · rw [← Finset.add_sum_erase Finset.univ (Function.update m k (m k-1)) (Finset.mem_univ k),
        ← Finset.add_sum_erase Finset.univ m (Finset.mem_univ k)]
    simp only [Function.update_self]
    have he : (∑ i ∈ Finset.univ.erase k, Function.update m k (m k-1) i) =
        ∑ i ∈ Finset.univ.erase k, m i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [he]
    omega

/-- The exact coefficient computed by the moment recurrence is a univariate
polynomial in the perturbation parameter, of degree at most total population.
No rational interpolation hypothesis is assumed. -/
theorem existsCoefficientPolynomial (D B : κ → ι → ℚ)
    (m : κ → ℕ) (n : ι →₀ ℕ) :
    ∃ P : ℚ[X], P.natDegree ≤ populationDegree n ∧
      ∀ t : ℚ, P.eval t = G (perturb D B t) m n := by
  classical
  let s := populationDegree n
  have outer : ∀ s : ℕ, ∀ m : κ → ℕ, ∀ n : ι →₀ ℕ, populationDegree n = s →
      ∃ P : ℚ[X], P.natDegree ≤ s ∧ ∀ t : ℚ, P.eval t = G (perturb D B t) m n := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro m n hs
      have inner : ∀ q : ℕ, ∀ m : κ → ℕ, (∑ i, m i) = q →
          ∃ P : ℚ[X], P.natDegree ≤ s ∧ ∀ t : ℚ, P.eval t = G (perturb D B t) m n := by
        intro q
        induction q using Nat.strong_induction_on with
        | h q iq =>
          intro m hm
          by_cases hzero : ∀ k, m k = 0
          · refine ⟨Polynomial.C (if n = 0 then (1 : ℚ) else 0), by rw [Polynomial.natDegree_C]; omega, ?_⟩
            intro t
            by_cases he : n = 0 <;> simp [G, moments, hzero, MvPowerSeries.coeff_one, he]
          · push Not at hzero
            obtain ⟨k, hk⟩ := hzero
            let m' := Function.update m k (m k-1)
            have hd := decrementMultiplicity m k hk
            change bump m' k = m ∧ (∑ i, m' i) < ∑ i, m i at hd
            obtain ⟨Q, hQ, evQ⟩ := iq _ (hd.2.trans_eq hm) m' rfl
            have prevPoly (j : ι) :
                ∃ R : ℚ[X], (R = 0 ∨ R.natDegree+1 ≤ s) ∧
                  ∀ t : ℚ, R.eval t = prev (perturb D B t) m n j := by
              by_cases h : single j 1 ≤ n
              · have hdeg := predecessorDegree n j h
                obtain ⟨R, hR, evR⟩ := ih _ (by omega) m (n-single j 1) rfl
                exact ⟨R, Or.inr (by omega), fun t => by simpa [prev, h] using evR t⟩
              · exact ⟨0, Or.inl rfl, fun t => by simp [prev, h]⟩
            choose R hR evR using prevPoly
            let P := Q + ∑ j, pencilEntry (D k j) (B k j) * R j
            refine ⟨P, ?_, ?_⟩
            · refine Polynomial.natDegree_add_le_of_degree_le hQ ?_
              apply Polynomial.natDegree_sum_le_of_forall_le
              intro j _
              rcases hR j with hz | hj
              · simp [hz]
              · exact Polynomial.natDegree_mul_le.trans
                  (by have hd := pencilEntry_degree (D k j) (B k j); omega)
            · intro t
              have hc := ceCoeff (perturb D B t) m' k n
              rw [hd.1] at hc
              dsimp only [P]
              rw [Polynomial.eval_add, Polynomial.eval_finsetSum, evQ, hc]
              congr 1
              apply Finset.sum_congr rfl
              intro j _
              rw [Polynomial.eval_mul, evR]
              have he : (pencilEntry (D k j) (B k j)).eval t = perturb D B t k j := by
                simp only [pencilEntry, perturb, Polynomial.eval_add, Polynomial.eval_mul,
                  Polynomial.eval_C, Polynomial.eval_X]
                ring
              rw [he]
      exact inner _ m rfl
  exact outer s m n rfl

/-- The result at the unperturbed instance is recovered from the actual
nondegenerate grid samples of the true multivariate-series coefficient. -/
theorem recoverCoefficientAtZero (D B : κ → ι → ℚ)
    (h : ∀ T, CoMoMIndexAdapter.LocalMinors B T)
    (m : κ → ℕ) (n : ι →₀ ℕ) :
    (Lagrange.interpolate
      (CoMoMParameterDegree.goodSamples D B (populationDegree n)) id
      (fun t => G (perturb D B t) m n)).eval 0 = G D m n := by
  obtain ⟨P, hd, ev⟩ := existsCoefficientPolynomial D B m n
  simp_rw [← ev]
  rw [CoMoMParameterDegree.interpolateActualGood D B _ h P hd, ev]
  congr 1
  funext k j
  simp [perturb]

end CoMoMCoefficientGrowth

#print axioms CoMoMCoefficientGrowth.existsCoefficientPolynomial

#print axioms CoMoMCoefficientGrowth.recoverCoefficientAtZero
