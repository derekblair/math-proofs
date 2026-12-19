import Mathlib

/-! # Iterated integration over the ordered anchor simplex

With the anchor coordinates `x 1, …, x K` of the order polytope fixed in `0 < x 1 < ⋯ < x K < 1`,
every other label of the oracle poset is free in an interval whose endpoints are anchor
coordinates, so the polytope fibers over the ordered anchor simplex.  After the private labels
are integrated out, the remaining integrand is the polynomial of
`MathProofs.HasseStarForest.ItemPolynomial`, and this file integrates such polynomials over the
ordered simplex.

`iterIntegral K f y` integrates `f` over `{0 < x 0 < ⋯ < x (K-1) < y}`, first coordinate
innermost.  `iterIntegral_eval` evaluates it on every polynomial: each monomial
`∏ i, x i ^ a i` contributes `y ^ (∑ a + K) * monoDen a` with
`monoDen a = ∏_t (t + 1 + ∑_{i ≤ t} a i)⁻¹`, the prefix product of the written reduction.
`orderedMoment` is the same functional as an exact rational, the form the prime filter consumes,
and `iterIntegral_eval_cast` identifies the two.  `iterIntegral_one` records the volume of the
ordered simplex itself. -/

namespace HasseStarForest.OrderedIntegral

open scoped BigOperators

section MonoDen

variable {K : ℕ}

/-- Cumulative exponent through anchor `t`: `∑_{i ≤ t} a i`. -/
def prefixSum (a : Fin K → ℕ) (t : Fin K) : ℕ := ∑ i ∈ Finset.Iic t, a i

/-- The ordered-simplex moment of the monomial `∏ i, x i ^ a i`:
`∏_t (t + 1 + ∑_{i ≤ t} a i)⁻¹`. -/
def monoDen {F : Type*} [Field F] (a : Fin K → ℕ) : F :=
  ∏ t : Fin K, (((t : ℕ) + 1 + prefixSum a t : ℕ) : F)⁻¹

theorem prefixSum_castSucc (a : Fin (K + 1) → ℕ) (t : Fin K) :
    prefixSum a (Fin.castSucc t) = prefixSum (fun i => a (Fin.castSucc i)) t := by
  simp only [prefixSum, Fin.sum_Iic_castSucc]

theorem prefixSum_last (a : Fin (K + 1) → ℕ) : prefixSum a (Fin.last K) = ∑ i, a i := by
  simp only [prefixSum, ← Fin.top_eq_last, Finset.Iic_top]

/-- Peeling the last anchor off a moment: the new factor is
`(K + 1 + ∑ i, a i)⁻¹`. -/
theorem monoDen_castSucc {F : Type*} [Field F] (a : Fin (K + 1) → ℕ) :
    monoDen (F := F) a = monoDen (fun i => a (Fin.castSucc i)) *
      (((K : ℕ) + 1 + prefixSum a (Fin.last K) : ℕ) : F)⁻¹ := by
  simp only [monoDen, Fin.prod_univ_castSucc, prefixSum_castSucc, Fin.val_castSucc, Fin.val_last]

/-- The moment of the constant monomial is the reciprocal factorial, the volume of the simplex. -/
theorem monoDen_zero (K : ℕ) :
    (monoDen (F := ℝ) (fun _ : Fin K => 0)) = ((K.factorial : ℕ) : ℝ)⁻¹ := by
  simp only [monoDen, prefixSum, Finset.sum_const_zero, add_zero]
  rw [Finset.prod_inv_distrib, Fin.prod_univ_eq_prod_range (fun i => ((i + 1 : ℕ) : ℝ)) K,
    Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]

end MonoDen

/-! ### The iterated integral -/

/-- The iterated integral of `f` over `{0 < x 0 < ⋯ < x (K-1) < y}`, first coordinate
innermost; for `K = 0` it is the value at the empty tuple. -/
noncomputable def iterIntegral : (K : ℕ) → ((Fin K → ℝ) → ℝ) → ℝ → ℝ
  | 0, f, _ => f 0
  | K + 1, f, y => ∫ z in (0 : ℝ)..y, iterIntegral K (fun x => f (Fin.snoc x z)) z

@[simp] theorem iterIntegral_zero (f : (Fin 0 → ℝ) → ℝ) (y : ℝ) : iterIntegral 0 f y = f 0 := rfl

@[simp] theorem iterIntegral_succ (K : ℕ) (f : (Fin (K + 1) → ℝ) → ℝ) (y : ℝ) :
    iterIntegral (K + 1) f y
      = ∫ z in (0 : ℝ)..y, iterIntegral K (fun x => f (Fin.snoc x z)) z := rfl

/-- Every finite sum of monomials integrates term by term to the prefix product. -/
theorem iterIntegral_sum_monomial {A : Type*} (K : ℕ) (s : Finset A) (c : A → ℝ)
    (e : A → Fin K → ℕ) (y : ℝ) :
    iterIntegral K (fun x => ∑ a ∈ s, c a * ∏ i, (x i) ^ (e a i)) y
      = ∑ a ∈ s, c a * y ^ (∑ i, e a i + K) * monoDen (e a) := by
  induction K generalizing s c y with
  | zero =>
    simp [iterIntegral, monoDen]
  | succ K ih =>
    rw [iterIntegral]
    have hreshape (z : ℝ) :
        (fun x : Fin K → ℝ => ∑ a ∈ s, c a * ∏ i : Fin (K + 1), (Fin.snoc x z) i ^ e a i)
          = fun x => ∑ a ∈ s, (c a * z ^ e a (Fin.last K)) * ∏ i : Fin K, x i ^ e a (Fin.castSucc i) := by
      funext x
      apply Finset.sum_congr rfl
      intro a _
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      ring
    have hint : (fun z => iterIntegral K
        (fun x => ∑ a ∈ s, c a * ∏ i : Fin (K + 1), (Fin.snoc x z) i ^ e a i) z)
        = fun z => ∑ a ∈ s, (c a * monoDen (fun i => e a (Fin.castSucc i))) *
            z ^ (e a (Fin.last K) + ∑ i : Fin K, e a (Fin.castSucc i) + K) := by
      funext z
      rw [hreshape z,
        ih s (fun a => c a * z ^ e a (Fin.last K)) (fun a i => e a (Fin.castSucc i)) z]
      apply Finset.sum_congr rfl
      intro a _
      ring
    rw [hint]
    rw [intervalIntegral.integral_finsetSum
      (f := fun a z => (c a * monoDen (fun i => e a (Fin.castSucc i))) *
        z ^ (e a (Fin.last K) + ∑ i : Fin K, e a (Fin.castSucc i) + K))
      (fun a _ => ((continuous_pow
          (e a (Fin.last K) + ∑ i : Fin K, e a (Fin.castSucc i) + K)).const_mul
        (c a * monoDen (fun i => e a (Fin.castSucc i)))).intervalIntegrable 0 y)]
    apply Finset.sum_congr rfl
    intro a _
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _),
      sub_zero, monoDen_castSucc, prefixSum_last, Fin.sum_univ_castSucc, div_eq_mul_inv]
    have h1 : e a (Fin.last K) + ∑ i : Fin K, e a (Fin.castSucc i) + K + 1
        = K + 1 + (∑ i : Fin K, e a (Fin.castSucc i) + e a (Fin.last K)) := by omega
    have h3 : (∑ i : Fin K, e a (Fin.castSucc i) + e a (Fin.last K)) + (K + 1)
        = K + 1 + (∑ i : Fin K, e a (Fin.castSucc i) + e a (Fin.last K)) := by omega
    rw [h1, h3]
    push_cast
    ring

/-- A product over the support of an exponent vector is the product over all anchors. -/
theorem prod_support_eq_univ {R : Type*} [CommMonoidWithZero R] [DecidableEq (Fin K)]
    (x : Fin K → R) (a : Fin K →₀ ℕ) : ∏ i ∈ a.support, x i ^ a i = ∏ i, x i ^ a i := by
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i _ hi
  rw [Finsupp.notMem_support_iff.mp hi, pow_zero]

/-- The iterated integral of a polynomial is its monomial expansion integrated term by term. -/
theorem iterIntegral_eval {K : ℕ} (f : MvPolynomial (Fin K) ℝ) (y : ℝ) :
    iterIntegral K (fun x => MvPolynomial.eval x f) y
      = ∑ a ∈ f.support, f.coeff a * y ^ (∑ i, a i + K) * monoDen (⇑a) := by
  have h : (fun x => MvPolynomial.eval x f)
      = fun x => ∑ a ∈ f.support, f.coeff a * ∏ i, x i ^ a i := by
    funext x
    rw [MvPolynomial.eval_eq]
    apply Finset.sum_congr rfl
    intro a _
    rw [prod_support_eq_univ]
  rw [h]
  exact iterIntegral_sum_monomial K f.support f.coeff (fun a i => a i) y

/-! ### The algebraic moment over `ℚ` -/

/-- The ordered-simplex moment of a rational polynomial, as an exact rational number:
each monomial of the support contributes its coefficient times its prefix product. -/
def orderedMoment {K : ℕ} (f : MvPolynomial (Fin K) ℚ) : ℚ :=
  ∑ a ∈ f.support, f.coeff a * monoDen (⇑a)

theorem orderedMoment_eq_sum {K : ℕ} (f : MvPolynomial (Fin K) ℚ)
    (s : Finset (Fin K →₀ ℕ)) (h : f.support ⊆ s) :
    orderedMoment f = ∑ a ∈ s, f.coeff a * monoDen (⇑a) := by
  unfold orderedMoment
  rw [Finset.sum_subset h]
  intro a _ ha
  rw [MvPolynomial.notMem_support_iff.mp ha, zero_mul]

@[simp] theorem orderedMoment_zero {K : ℕ} : orderedMoment (0 : MvPolynomial (Fin K) ℚ) = 0 := by
  simp [orderedMoment]

theorem orderedMoment_add {K : ℕ} (f g : MvPolynomial (Fin K) ℚ) :
    orderedMoment (f + g) = orderedMoment f + orderedMoment g := by
  rw [orderedMoment_eq_sum (f + g) (f.support ∪ g.support) MvPolynomial.support_add,
    orderedMoment_eq_sum f (f.support ∪ g.support) Finset.subset_union_left,
    orderedMoment_eq_sum g (f.support ∪ g.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul]

theorem orderedMoment_sum {K : ℕ} {A : Type*} (s : Finset A) (f : A → MvPolynomial (Fin K) ℚ) :
    orderedMoment (∑ a ∈ s, f a) = ∑ a ∈ s, orderedMoment (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, orderedMoment_add, ih]

theorem orderedMoment_const_mul {K : ℕ} (c : ℚ) (f : MvPolynomial (Fin K) ℚ) :
    orderedMoment (MvPolynomial.C c * f) = c * orderedMoment f := by
  classical
  have hsup : (MvPolynomial.C c * f).support ⊆ f.support := by
    intro a ha
    by_contra h
    have h0 : (MvPolynomial.C c * f).coeff a = 0 := by
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.notMem_support_iff.mp h, mul_zero]
    exact MvPolynomial.notMem_support_iff.mpr h0 ha
  rw [orderedMoment_eq_sum (MvPolynomial.C c * f) f.support hsup,
    orderedMoment_eq_sum f f.support (le_refl _)]
  rw [Finset.sum_congr rfl (fun a _ => by rw [MvPolynomial.coeff_C_mul, mul_assoc]),
    Finset.mul_sum]

theorem orderedMoment_mono {K : ℕ} (a : Fin K → ℕ) :
    orderedMoment (∏ t, MvPolynomial.X t ^ a t) = monoDen a := by
  classical
  rw [MvPolynomial.prod_X_pow]
  have hs : (MvPolynomial.monomial (Finsupp.indicator Finset.univ fun i _ => a i) (1 : ℚ)).support
      = {Finsupp.indicator Finset.univ fun i _ => a i} := by
    simp [MvPolynomial.support_monomial]
  simp only [orderedMoment, hs, Finset.sum_singleton, MvPolynomial.coeff_monomial, ↓reduceIte,
    one_mul]
  congr 1
  funext t
  simp [Finsupp.indicator_apply]

/-- The iterated integral of a rational polynomial (evaluated in `ℝ`) is the real value of its
exact ordered moment. -/
theorem iterIntegral_eval_cast {K : ℕ} (f : MvPolynomial (Fin K) ℚ) :
    iterIntegral K (fun x => MvPolynomial.eval x (MvPolynomial.map (algebraMap ℚ ℝ) f)) 1
      = (orderedMoment f : ℝ) := by
  classical
  have hmd : ∀ a : Fin K →₀ ℕ, ((monoDen (⇑a) : ℚ) : ℝ) = monoDen (⇑a) := by
    intro a
    rw [monoDen,
      Rat.cast_prod (Finset.univ : Finset (Fin K)) (fun t => (((t : ℕ) + 1 + prefixSum (⇑a) t : ℕ) : ℚ)⁻¹)]
    apply Finset.prod_congr rfl
    intro t _
    simp only [Rat.cast_inv, Rat.cast_natCast]
  rw [iterIntegral_eval,
    MvPolynomial.support_map_of_injective _ (fun a b h => Rat.cast_injective h)]
  have e1 : ∀ a ∈ f.support,
      (algebraMap ℚ ℝ (f.coeff a)) * 1 ^ (∑ i, a i + K) * monoDen (⇑a)
        = ((f.coeff a * monoDen (⇑a) : ℚ) : ℝ) := by
    intro a _
    show ((f.coeff a : ℚ) : ℝ) * 1 ^ (∑ i, a i + K) * monoDen (⇑a) = _
    rw [one_pow, mul_one, ← hmd a, ← Rat.cast_mul]
  simp only [MvPolynomial.coeff_map]
  rw [Finset.sum_congr rfl e1, ← Rat.cast_sum f.support (fun a => f.coeff a * monoDen (⇑a))]
  rfl

/-- Sanity: the ordered simplex `{0 < x 0 < ⋯ < x (K-1) < 1}` has volume `1 / K!`. -/
theorem iterIntegral_one (K : ℕ) :
    iterIntegral K (fun _ => (1 : ℝ)) 1 = ((K.factorial : ℕ) : ℝ)⁻¹ := by
  have h := iterIntegral_eval (K := K) (MvPolynomial.C (1 : ℝ)) (1 : ℝ)
  rw [MvPolynomial.support_C] at h
  simp only [one_ne_zero, ↓reduceIte] at h
  simp only [MvPolynomial.eval_C, Finset.sum_singleton, MvPolynomial.coeff_C, ↓reduceIte,
    one_pow, mul_one, one_mul, Finsupp.coe_zero] at h
  exact h.trans (monoDen_zero K)

end HasseStarForest.OrderedIntegral
