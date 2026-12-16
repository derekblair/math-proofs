import HasseMinorChecks
import HasseExecutablePoint

/-! Filter the actual positive integer grid by direct determinant
checks at every restricted alphabet. No polynomial is constructed
at run time. -/
namespace HasseCounting.Exec
open CoMoMRecursiveGeneric CoMoMGenericMinors CoMoMActualStep CoMoMRecursiveEvaluator
open CoMoMCoefficientGrowth GapTupleCoefficients

variable {K : Type} [Fintype K] [DecidableEq K]

def pass : (r : ℕ) → (K → Alphabet r → ℚ) → Bool
  | 0, _ => true
  | r+1, D => test (inactiveD (I := Alphabet r) D) && pass r (inactiveD D)

theorem pass_iff (r : ℕ) (D B : K → Alphabet r → ℚ) (t : ℚ) :
    pass r (perturb D B t) = true ↔ (recursiveBad r D B).eval t ≠ 0 := by
  induction r with
  | zero => simp [pass,recursiveBad]
  | succ r ih =>
    rw [pass,recursiveBad,Bool.and_eq_true,Polynomial.eval_mul,mul_ne_zero_iff]
    exact and_congr ((test_iff _).trans (minorProduct_eval_iff _ _ _).symm) (ih _ _)

variable {r : ℕ}

def grid (D B : K → Alphabet r → ℚ) (n : ℕ) : Finset ℚ :=
  (ExactPerturbation.grid (gridSize r (Fintype.card K) n)).filter
    (fun t => pass r (perturb D B t))

theorem grid_eq (D B : K → Alphabet r → ℚ) (n : ℕ) :
    grid D B n = recursiveGoodSamples r D B n := by
  ext t
  simp only [grid,recursiveGoodSamples,Finset.mem_filter,pass_iff,gridSize]

def interpolate (s : Finset ℚ) (f : ℚ → ℚ) :=
  ∑ t ∈ s, f t * ∏ u ∈ s.erase t, weight t u

def recover (D B : K → Alphabet r → ℚ) (n : ℕ) (p : Alphabet r → ℤ) : ℚ :=
  interpolate (grid D B n) (fun t => point r (perturb D B t) (fun _ => 1) p)

theorem recover_eq (D B : K → Alphabet r → ℚ) (n : ℕ) (p : Alphabet r →₀ ℤ) :
    recover D B n p = (Lagrange.interpolate (recursiveGoodSamples r D B n) id
      (fun t => evaluate r (perturb D B t) (fun _ => 1) p)).eval 0 := by
  rw [recover,grid_eq,← atZero_exact]
  unfold interpolate atZero
  apply Finset.sum_congr rfl
  intro t ht
  exact congrArg (fun z => z * ∏ u ∈ (recursiveGoodSamples r D B n).erase t, weight t u)
    (point_eq r _ (recursiveGoodSample_properties _ _ _ _ t ht).2 (fun _ => 1) (by simp) p)

theorem recover_exact (a : K → Alphabet r → Bool) (N : Pop (Alphabet r))
    (x : K → ℕ) (d : Alphabet r → ℕ) (hx : Function.Injective x) (hd : Function.Injective d)
    (l : List K) (nd : l.Nodup) (all : ∀ i, i ∈ l) :
    recover (matrix a) (integerMatrix x d) (populationDegree N) (signed N) =
      (tupleCount a l N : ℚ) := by
  rw [recover_eq]
  have h := interpolateIntegerPerturbedEvaluator r (matrix a) _ _ hx hd
    (fun _ => 1) (by simp) (signed N)
  rw [signed_nat,signedG_at_nonneg _ _ _ (by simp [signed]),
    signed_nat,VertexCoverMoments.G,rows_product a l nd all,coeff_countsTuples] at h
  exact h

end HasseCounting.Exec
