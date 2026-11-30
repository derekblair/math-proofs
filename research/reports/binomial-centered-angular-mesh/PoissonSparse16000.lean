namespace AgrawalIV1
open Real BinomialAngularKL
open scoped BigOperators

theorem agrawal_IV1_sparse_from_16000
    {n : ℕ} {p a : ℝ} (hn : 16000 ≤ n) (hp : 0 < p) (hp₂ : p ≤ 1/2)
    (hvar : (n:ℝ)*p*(1-p) ≤ 400) (ha : 1/6 ≤ a) (ha₁ : a ≤ 7/8) :
    ∑ k ∈ Finset.range (n+1), countMass n p k *
      exp ((1-a)*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)) ≤ rateBound a :=
  sparse_from_16000_of_poissonHead hn hp hp₂ hvar ha ha₁
    (poissonHeadGuard_of_secants (poissonSecantGuard_of_int_blocked poissonIntCensus))

#print axioms agrawal_IV1_sparse_from_16000
end AgrawalIV1
