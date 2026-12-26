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


namespace BinomialAngularKL

open Real BigOperators
noncomputable def countMass (n : ℕ) (p : ℝ) (k : ℕ) : ℝ := binMass p k (n-k)

theorem countMass_nonneg (n k : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    0 ≤ countMass n p k := by
  unfold countMass binMass
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _))
    (pow_nonneg (sub_nonneg.mpr hp₁) _)

theorem countMass_sum (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n+1), countMass n p k = 1 := by
  have hs := add_pow p (1-p) n
  rw [show p+(1-p)=1 by ring, one_pow] at hs
  calc
    _ = ∑ k ∈ Finset.range (n+1), p^k*(1-p)^(n-k)*(n.choose k : ℝ) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      unfold countMass binMass
      rw [Nat.add_sub_of_le hkn]
      ring
    _ = 1 := hs.symm


end BinomialAngularKL

namespace BinomialAngularKL
open Real
open scoped BigOperators
noncomputable def tiltedTerm (n : ℕ) (p x : ℝ) (k : ℕ) : ℝ :=
  binMass p k (n-k)*exp (x*(n:ℝ)*bernKL ((k:ℝ)/n) p)

noncomputable def tiltedSum (n : ℕ) (p x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), tiltedTerm n p x k

theorem tiltedTerm_eq {n k : ℕ} (hn : 0<n) (hk : k≤n) {p x : ℝ}
    (hp : 0<p) (hp1 : p<1) :
    tiltedTerm n p x k =
      binMass ((k:ℝ)/n) k (n-k)*exp (-(1-x)*(n:ℝ)*bernKL ((k:ℝ)/n) p) := by
  have hs : k+(n-k)=n := Nat.add_sub_of_le hk
  have hc : (k:ℝ)+((n-k:ℕ):ℝ)=(n:ℝ) := by exact_mod_cast hs
  have h := binomial_tilt p x k (n-k) hp hp1 (hs.symm ▸ hn)
  simpa [tiltedTerm,hc] using h

private theorem bernKL_one {p : ℝ} (hp : 0<p) (_hp1 : p<1) :
    bernKL 1 p = -log p := by
  unfold bernKL
  simp only [one_mul,sub_self,zero_div,zero_mul,add_zero]
  rw [log_div one_ne_zero hp.ne',log_one,zero_sub]

noncomputable def completeTailMoment (n : ℕ) (p x : ℝ) (tails : ℕ → Prop) : ℝ := by
  classical
  exact ∑ k ∈ Finset.range (n+1), if tails k then tiltedTerm n p x k else binMass p k (n-k)

end BinomialAngularKL

namespace BinomialAngularKL
open Real
theorem binMass_reflect (p : ℝ) (k l : ℕ) :
    binMass (1-p) l k = binMass p k l := by
  unfold binMass
  rw [Nat.add_comm l k,← Nat.choose_symm_add (a:=k) (b:=l),show 1-(1-p)=p by ring]
  ring

theorem bernKL_reflect_fixture (p q : ℝ) :
    bernKL (1-q) (1-p) = bernKL q p := by
  unfold bernKL
  rw [show 1-(1-q)=q by ring,show 1-(1-p)=p by ring]
  ring

theorem tiltedTerm_reflect {n k : ℕ} (hn : 0<n) (hk : k≤n) (p x : ℝ) :
    tiltedTerm n (1-p) x (n-k) = tiltedTerm n p x k := by
  have hnn : (n:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hc : ((n-k:ℕ):ℝ)/n = 1-(k:ℝ)/n := by
    rw [Nat.cast_sub hk]
    field_simp [hnn]
  unfold tiltedTerm
  rw [show n-(n-k)=k by omega,binMass_reflect,hc,bernKL_reflect_fixture]
end BinomialAngularKL



namespace BinomialAngularKL
open Real
open scoped BigOperators

/-- At the symmetric binomial parameter, the two one-sided increments
in IV.2 are exactly equal, not just bounded by a common envelope. -/
theorem upperMoment_half_identity {n : ℕ} (hn : 0<n) (x : ℝ) :
    2*completeTailMoment n (1/2) x (fun k : ℕ => (1/2:ℝ)*n<(k:ℝ))
      = tiltedSum n (1/2) x+1 := by
  classical
  let f (k : ℕ) := if (1/2:ℝ)*n<(k:ℝ) then tiltedTerm n (1/2) x k else binMass (1/2) k (n-k)
  have hsum : (∑ k ∈ Finset.range (n+1), f (n-k)) = ∑ k ∈ Finset.range (n+1), f k := by
    simpa using Finset.sum_range_reflect f (n+1)
  have hl (k : ℕ) (hk : k≤n) :
      f k+f (n-k) = tiltedTerm n (1/2) x k+countMass n (1/2) k := by
    have hnp : (0:ℝ)<n := by exact_mod_cast hn
    have he : (1:ℝ)-1/2=1/2 := by norm_num
    have hc : ((n-k:ℕ):ℝ)=(n:ℝ)-k := Nat.cast_sub hk
    have ht := tiltedTerm_reflect hn hk (1/2:ℝ) x
    rw [he] at ht
    have hm := binMass_reflect (1/2:ℝ) k (n-k)
    rw [he] at hm
    have hd : n-(n-k)=k := by omega
    by_cases h1 : (1/2:ℝ)*n<(k:ℝ)
    · have h2 : ¬(1/2:ℝ)*n<((n-k:ℕ):ℝ) := by rw [hc]; linarith
      simp only [f,if_pos h1,if_neg h2,hd,hm,countMass]
    · by_cases h2 : (1/2:ℝ)*n<((n-k:ℕ):ℝ)
      · simp only [f,if_neg h1,if_pos h2,ht,countMass]
        ring
      · have hkn : (k:ℝ)/(n:ℝ)=1/2 := by
          rw [hc] at h2
          apply (div_eq_iff hnp.ne').2
          linarith
        have hkl : bernKL (1/2) (1/2)=0 := by norm_num [bernKL]
        simp only [f,if_neg h1,if_neg h2,hd,hm,countMass,tiltedTerm,hkn,hkl,mul_zero,exp_zero,mul_one]
  change 2*(∑ k ∈ Finset.range (n+1), f k) = _
  calc
    _ = (∑ k ∈ Finset.range (n+1), (f k+f (n-k))) := by
      rw [Finset.sum_add_distrib,hsum]
      ring
    _ = (∑ k ∈ Finset.range (n+1), (tiltedTerm n (1/2) x k+countMass n (1/2) k)) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact hl k (by have := Finset.mem_range.mp hk; omega)
    _ = _ := by rw [Finset.sum_add_distrib,countMass_sum,←tiltedSum]

theorem agrawal_IV2_half_of_two_sided {n : ℕ} (hn : 0<n) {x : ℝ}
    (h : tiltedSum n (1/2) x≤2/sqrt (1-x)-1) :
    completeTailMoment n (1/2) x (fun k : ℕ => (1/2:ℝ)*n<(k:ℝ)) ≤ 1/sqrt (1-x) := by
  have hsym := upperMoment_half_identity hn x
  have he : (2:ℝ)/sqrt (1-x) = 2*(1/sqrt (1-x)) := by ring
  rw [he] at h
  linarith only [hsym,h]

#print axioms agrawal_IV2_half_of_two_sided
end BinomialAngularKL
