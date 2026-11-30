namespace AgrawalIV1
open Real BinomialAngularKL BigOperators

/-- The high-variance two-sided conjecture through tilt 5/6, including
zero and the small-tilt interval. The normal theorem supplies its own anchor. -/
theorem agrawal_IV1_normal_through_five_sixths {n : ℕ} {p x : ℝ}
    (hn : 0 < n) (hp : 0 < p) (hp1 : p < 1) (hx : 0 ≤ x) (hx' : x ≤ 5/6)
    (hσ : 20 ≤ sqrt ((n:ℝ)*(p*(1-p)))) :
    (∑ k ∈ Finset.range (n+1), (countMass n p k*
      exp (x*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)))) ≤ 2/sqrt (1-x)-1 := by
  by_cases h : x ≤ 1/8
  · apply agrawal_IV1_small_from_midpoint hn hp hp1 hx h
    have H := agrawal_IV1_normal (x:=1/4) hp.le hp1.le (by norm_num) (by norm_num) hσ
    have he (v : ℝ) : (1/4:ℝ)*v=v/4 := by ring
    simpa only [he,show (1-1/4:ℝ)=3/4 by norm_num] using H
  · exact agrawal_IV1_normal hp.le hp1.le (le_of_not_ge h) hx' hσ

#print axioms agrawal_IV1_normal_through_five_sixths

end AgrawalIV1
