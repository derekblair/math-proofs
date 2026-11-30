namespace AgrawalIV1
open Real
open scoped BigOperators
theorem agrawal_IV1_large_n_sparse
    {n : ℕ} {p a : ℝ} (hn : 55000 ≤ n) (hp : 0 < p) (hp₂ : p ≤ 1/2)
    (hvar : (n:ℝ)*p*(1-p) ≤ 400) (ha : 1/6 ≤ a) (ha₁ : a ≤ 7/8) :
    ∑ k ∈ Finset.range (n+1), BinomialAngularKL.countMass n p k *
      exp ((1-a)*((n:ℝ)*BinomialAngularKL.bernKL ((k:ℝ)/(n:ℝ)) p)) ≤ rateBound a :=
  large_n_sparse_of_poisson_int_blocked hn hp hp₂ hvar ha ha₁ poissonIntCensus
#print axioms agrawal_IV1_large_n_sparse
end AgrawalIV1
