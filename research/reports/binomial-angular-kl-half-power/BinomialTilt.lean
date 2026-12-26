import Mathlib

namespace BinomialAngularKL

open Real

noncomputable def binMass (p : ℝ) (k l : ℕ) : ℝ :=
  ((k+l).choose k : ℝ)*p^k*(1-p)^l

noncomputable def bernKL (q p : ℝ) : ℝ :=
  q*log (q/p)+(1-q)*log ((1-q)/(1-p))

private theorem exp_nat_log_of_pos_or_zero (r : ℝ) (k : ℕ) (h : k=0 ∨ 0<r) :
    exp ((k:ℝ)*log r) = r^k := by
  rcases h with rfl | hr
  · simp
  · rw [← log_pow, exp_log (pow_pos hr _)]

/-- Exact tilt from a binomial likelihood at p to its self-mode likelihood
at the observed frequency q=k/(k+l), including either endpoint count. -/
theorem binomial_tilt (p x : ℝ) (k l : ℕ) (hp : 0 < p) (hp' : p < 1)
    (hn : 0 < k+l) :
    let n : ℝ := (k:ℝ)+l
    let q : ℝ := (k:ℝ)/n
    binMass p k l * exp (x*n*bernKL q p) =
      binMass q k l * exp (-(1-x)*n*bernKL q p) := by
  let n : ℝ := (k:ℝ)+l
  let q : ℝ := (k:ℝ)/n
  have hnp : 0<n := by dsimp [n]; exact_mod_cast hn
  have hq : n*q=k := by dsimp [q]; field_simp [hnp.ne']
  have hq' : n*(1-q)=l := by dsimp [n] at *; linarith
  have hq0 : k=0 ∨ 0<q/p := by
    by_cases hk : k=0
    · exact Or.inl hk
    · exact Or.inr (div_pos (div_pos (by exact_mod_cast Nat.pos_of_ne_zero hk) hnp) hp)
  have hq1 : l=0 ∨ 0<(1-q)/(1-p) := by
    by_cases hl : l=0
    · exact Or.inl hl
    · refine Or.inr (div_pos ?_ (sub_pos.mpr hp'))
      exact (mul_pos_iff_of_pos_left hnp).1 (hq' ▸ (by exact_mod_cast Nat.pos_of_ne_zero hl))
  have hprod : binMass p k l * exp (n*bernKL q p) = binMass q k l := by
    have hsplit : n*bernKL q p = (k:ℝ)*log (q/p)+(l:ℝ)*log ((1-q)/(1-p)) := by
      unfold bernKL
      rw [mul_add,←mul_assoc, hq,←mul_assoc, hq']
    rw [hsplit, exp_add, exp_nat_log_of_pos_or_zero _ _ hq0,
      exp_nat_log_of_pos_or_zero _ _ hq1]
    unfold binMass
    simp only [div_pow]
    field_simp [hp.ne', (sub_pos.mpr hp').ne']
  change binMass p k l * exp (x*n*bernKL q p) =
      binMass q k l * exp (-(1-x)*n*bernKL q p)
  rw [show x*n*bernKL q p = n*bernKL q p + (-(1-x)*n*bernKL q p) by ring,
    exp_add, ←mul_assoc, hprod]

#print axioms binomial_tilt
end BinomialAngularKL
