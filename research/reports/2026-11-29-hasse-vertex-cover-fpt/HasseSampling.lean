import HasseStages

/-! Bound candidate tests and sample calls on the certified grid.
For each retained sample allow a full pass over the grid for its
Lagrange term. This also pays for a final accumulation stage. -/
namespace HasseCounting
open CoMoMRecursiveEvaluator CoMoMRecursiveGeneric CoMoMGenericMinors CoMoMParameterDegree
open CoMoMCoefficientGrowth GapTupleCoefficients

def gridSize (r m n : ℕ) := n+1+r*degreeBound r m
def gridFactor (R M : ℕ) := 1+R*degreeBound R M
def sampleFactor (R M : ℕ) :=
  gridFactor R M + gridFactor R M * (tree R M R+gridFactor R M+1)

theorem grid_bound {r m R M : ℕ} (hr : r ≤ R) (hm : m ≤ M) (n : ℕ) :
    gridSize r m n ≤ gridFactor R M * (n+1) := by
  have p : r*degreeBound r m ≤ R*degreeBound R M := by
    unfold degreeBound
    gcongr
  unfold gridSize gridFactor
  rw [Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add_left (p.trans (Nat.le_mul_of_pos_right _ (by omega))) _

theorem sample_bound {R M g n : ℕ} (h : g ≤ gridFactor R M*(n+1))
    (l : Finset ℚ) (hl : l.card ≤ g) (f : ℚ → Job)
    (hf : ∀ t, (f t).stages ≤ tree R M R*(n+1)) :
    g + (∑ t ∈ l, ((f t).stages + g + 1)) ≤ sampleFactor R M*(n+1)^2 := by
  let p := tree R M R+gridFactor R M+1
  have b : (∑ t ∈ l, ((f t).stages+g+1)) ≤ l.card*(p*(n+1)) := by
    rw [← smul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro t _
    unfold p
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add (Nat.add_le_add (hf t) h) (by omega)
  unfold sampleFactor
  rw [Nat.add_mul]
  refine Nat.add_le_add (h.trans ?_) (b.trans ?_)
  · rw [sq,← Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ (by omega)
  · apply (Nat.mul_le_mul_right _ (hl.trans h)).trans
    change gridFactor R M * (n+1) * (p * (n+1)) ≤ gridFactor R M*p*(n+1)^2
    exact le_of_eq (by ring)

variable {K : Type} [Fintype K] [DecidableEq K] {r : ℕ}

def weight (t u : ℚ) : ℚ := (t-u)⁻¹ * (-u)

noncomputable def atZero (s : Finset ℚ) (f : ℚ → ℚ) :=
  ∑ t ∈ s, f t * ∏ u ∈ s.erase t, weight t u

theorem atZero_exact (s : Finset ℚ) (f : ℚ → ℚ) :
    atZero s f = (Lagrange.interpolate s id f).eval 0 := by
  simp only [atZero,weight,Lagrange.interpolate_apply,Lagrange.basis,Lagrange.basisDivisor,
    Polynomial.eval_finsetSum,Polynomial.eval_prod,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_sub,Polynomial.eval_X,id_eq,zero_sub]

noncomputable def sampled (a : K → Alphabet r → Bool) (N : Pop (Alphabet r)) : Job :=
  let D := matrix a
  let B := integerMatrix (serial K) (serial (Alphabet r))
  let g := gridSize r (Fintype.card K) (populationDegree N)
  let l := recursiveGoodSamples r D B (populationDegree N)
  let f := fun t => batch r (perturb D B t) (fun _ => 1) (signed N)
  ⟨atZero l (fun t => (f t).value),
    g + ∑ t ∈ l, ((f t).stages + g + 1)⟩

theorem sampled_value (a : K → Alphabet r → Bool) (N : Pop (Alphabet r)) :
    (sampled a N).value = solve a N := by
  simp only [sampled,atZero_exact,batch_exact,solve]

theorem sampled_stages {R M : ℕ} (hr : r ≤ R) (hm : Fintype.card K ≤ M)
    (a : K → Alphabet r → Bool) (N : Pop (Alphabet r)) :
    (sampled a N).stages ≤ sampleFactor R M*(populationDegree N+1)^2 := by
  apply sample_bound (grid_bound hr hm (populationDegree N))
  · unfold recursiveGoodSamples
    exact (Finset.card_filter_le _ _).trans (ExactPerturbation.grid_card _).le
  · intro t
    have hp : Within (signed N) (populationDegree N) := by
      intro j
      simp only [signed,Finsupp.mapRange_apply,Int.toNat_natCast]
      exact Finset.single_le_sum (f := fun i => N i) (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
    exact (batch_bound hm r hr _ _ _ hp).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hr))

end HasseCounting
