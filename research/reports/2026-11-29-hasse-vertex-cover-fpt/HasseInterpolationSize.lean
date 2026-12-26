import HasseFractions

/-! Products and partial sums in interpolation at zero.
The estimate permits unreduced denominators throughout the sum. -/
namespace HasseCounting
open CoMoMActualStep CoMoMRecursiveEvaluator CoMoMRecursiveGeneric
open CoMoMGenericMinors CoMoMCoefficientGrowth GapTupleCoefficients

def interpBudget (g b : ℕ) := g * (b + g * (g+g+1+g) + 1)

theorem weight_size {g : ℕ} {t u : ℚ} (ht : Fraction t g) (hu : Fraction u g)
    (ne : u ≠ t) : Fraction (weight t u) (g+g+1+g) := by
  have h := ht.add hu.neg
  rw [← sub_eq_add_neg] at h
  exact (h.inv (sub_ne_zero.mpr ne.symm)).mul hu.neg

theorem interp_partial {g b : ℕ} {s : Finset ℚ} {f : ℚ → ℚ} (hc : s.card ≤ g)
    (grid : ∀ t ∈ s, Fraction t g) (values : ∀ t ∈ s, Fraction (f t) b)
    (l : Finset ℚ) (hl : l ⊆ s) :
    Fraction (∑ t ∈ l, f t * ∏ u ∈ s.erase t, weight t u) (interpBudget g b) := by
  have h (t) (ht : t ∈ l) :
      Fraction (f t * ∏ u ∈ s.erase t, weight t u) (b + g * (g+g+1+g)) := by
    apply (values t (hl ht)).mul
    refine (Fraction.prod (s.erase t) (weight t) fun u hu => ?_).mono
      (Nat.mul_le_mul_right _ ((Finset.card_erase_le).trans hc))
    obtain ⟨ne,h⟩ := Finset.mem_erase.mp hu
    exact weight_size (grid t (hl ht)) (grid u h) ne
  exact (Fraction.sum _ _ h).mono (Nat.mul_le_mul_right _ ((Finset.card_le_card hl).trans hc))

variable {K : Type} [Fintype K] [DecidableEq K] {r R M : ℕ}

theorem sampled_size (hr : r ≤ R) (hm : Fintype.card K ≤ M)
    (a : K → Alphabet r → Bool) (N : Pop (Alphabet r)) :
    Fraction (sampled a N).value (interpBudget (gridFactor R M*(populationDegree N+1))
      (bitBudget R M (populationDegree N))) := by
  let B := integerMatrix (serial K) (serial (Alphabet r))
  let s := recursiveGoodSamples r (matrix a) B (populationDegree N)
  have z := grid_bound hr hm (populationDegree N)
  refine interp_partial (s := s)
    (f := fun t => (batch r (perturb (matrix a) B t) (fun _ => 1) (signed N)).value)
    ?_ ?_ ?_ s (Finset.Subset.refl s)
  · exact (Finset.card_filter_le _ _).trans ((ExactPerturbation.grid_card _).le.trans z)
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
    rw [← Nat.cast_add_one]
    exact Fraction.nat (Nat.le_trans (Finset.mem_range.mp hx) (z.trans Nat.lt_two_pow_self.le))
  · intro t ht
    obtain ⟨x,hx,e⟩ := (ready_sample hr hm a N t ht).value
    rw [e]
    exact Fraction.nat hx.le

def interpFactor (R M : ℕ) := interpBudget (gridFactor R M) (bitFactor R M)

theorem interp_bound (R M n : ℕ) :
    interpBudget (gridFactor R M*(n+1)) (bitBudget R M n) ≤ interpFactor R M*(n+1)^3 := by
  let g := gridFactor R M
  have p : g*(n+1)+g*(n+1)+1+g*(n+1) ≤ (g+g+1+g)*(n+1) := by
    simp only [Nat.add_mul,Nat.one_mul]
    omega
  have h := Nat.mul_le_mul_left (g*(n+1)) p
  have u := Nat.add_le_add (Nat.add_le_add (bit_budget R M n) h)
    (show 1 ≤ (n+1)^2 by exact Nat.succ_le_of_lt (by positivity))
  refine (Nat.mul_le_mul_left (g*(n+1)) u).trans ?_
  unfold interpFactor interpBudget
  unfold g
  exact le_of_eq (by ring)

end HasseCounting
