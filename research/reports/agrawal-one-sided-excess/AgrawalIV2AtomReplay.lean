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

/-- A uniform analytic bound for the nontrivial atom in a one-sided
binomial likelihood ratio with only one strict-tail outcome. -/
theorem single_atom_tilt_increment_bound {z a : ℝ}
    (hz : 0≤z) (ha : 0<a) (ha1 : a≤1) :
    z^a-z ≤ (1-a)/(1+a) := by
  have h := geom_mean_le_arith_mean2_weighted (w₁:=a) (w₂:=1-a)
    (p₁:=z*exp 1) (p₂:=1) ha.le (sub_nonneg.mpr ha1) (by positivity) (by norm_num) (by ring)
  have hexp : (exp 1)^a=exp a := by rw [Real.rpow_def_of_pos (exp_pos _),log_exp,one_mul]
  rw [one_rpow,mul_one,mul_rpow hz (exp_nonneg _),hexp] at h
  have he := mul_le_mul_of_nonneg_right h (exp_nonneg (-a))
  rw [mul_assoc,← exp_add,add_neg_cancel,exp_zero,mul_one] at he
  have hr : (a*(z*exp 1)+(1-a)*1)*exp (-a) =
      z*(a*exp (1-a))+(1-a)*exp (-a) := by
    rw [show 1-a=1+(-a) by ring,exp_add]
    ring
  rw [hr] at he
  have hs := exp_le_exp.mpr (show log a+1-a≤0 by linarith [log_le_sub_one_of_pos ha])
  rw [show log a+1-a=log a+(1-a) by ring,exp_add,exp_log ha,exp_zero] at hs
  have hsn : z*(a*exp (1-a))≤z := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hs hz
  have he' : exp (-a)≤(1+a)⁻¹ := by
    rw [exp_neg]
    exact inv_anti₀ (by positivity) (by simpa [add_comm] using add_one_le_exp a)
  have he'' := mul_le_mul_of_nonneg_left he' (sub_nonneg.mpr ha1)
  rw [← div_eq_mul_inv] at he''
  linarith

theorem single_atom_tilt_one_sided {z a : ℝ} (hz : 0≤z) (ha : 0<a) (ha1 : a≤1) :
    1+z^a-z ≤ 1/sqrt a := by
  have h := single_atom_tilt_increment_bound hz ha ha1
  have h₀ : 1+(1-a)/(1+a)=2/(1+a) := by field_simp [show 1+a ≠ 0 by positivity]; ring
  have h₁ : (2:ℝ)/(1+a) ≤ 1/sqrt a := by
    apply (div_le_div_iff₀ (by positivity) (sqrt_pos.2 ha)).2
    nlinarith [sq_nonneg (sqrt a-1),sq_sqrt ha.le]
  linarith

#print axioms single_atom_tilt_one_sided
end BinomialAngularKL




namespace BinomialAngularKL
open Real Set

private theorem log_le_symmetric_secant {a : ℝ} (ha : 0<a) (ha1 : a≤1) :
    log a ≤ -2*(1-a)/(1+a) := by
  let f := fun z : ℝ => log z+2*(1-z)/(1+z)
  have hf (z : ℝ) (hz : 0<z) :
      HasDerivAt f ((z-1)^2/(z*(1+z)^2)) z := by
    have hi := hasDerivAt_id z
    have hn := (hi.const_sub 1).const_mul 2
    have hd := hi.const_add 1
    have H := (hasDerivAt_log hz.ne').add (hn.div hd (by dsimp; positivity))
    convert H using 1
    · funext t
      rfl
    · dsimp
      field_simp [hz.ne',show 1+z≠0 by positivity]
      ring
  have hm : MonotoneOn f (Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi _) (fun z hz => (hf z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hf z (interior_subset hz)).differentiableAt.differentiableWithinAt)
      (fun z hz => by
        have hz' : 0<z := interior_subset hz
        rw [(hf z hz').deriv]
        exact div_nonneg (sq_nonneg _) (by positivity))
  have h := hm (show a∈Ioi (0:ℝ) from ha) (show (1:ℝ)∈Ioi 0 by norm_num) ha1
  have hF : f 1=0 := by simp [f]
  rw [hF] at h
  dsimp [f] at h
  have hh : log a ≤ -(2*(1-a)/(1+a)) := by linarith only [h]
  exact hh.trans_eq (by ring)

/-- The sharp constant for the one-atom class is at most `2/e`
on the excess moment, uniformly over all admissible tilts. -/
theorem single_atom_tilt_sharp_excess {z a : ℝ} (hz : 0≤z) (ha : 0<a) (ha1 : a≤1) :
    z^a-z ≤ (2*exp (-1))*(1/sqrt a-1) := by
  rcases ha1.eq_or_lt with h | h
  · subst a
    simp
  let t := log a/(1-a)
  have hA : 0<1-a := sub_pos.mpr h
  have hS : 0<sqrt a := sqrt_pos.2 ha
  have hS₁ : sqrt a≤1 := by simpa using sqrt_le_sqrt ha1
  have hAM := geom_mean_le_arith_mean2_weighted (w₁:=a) (w₂:=1-a)
    (p₁:=z*exp (-t)) (p₂:=1) ha.le hA.le (by positivity) (by norm_num) (by ring)
  have ex : (exp (-t))^a=exp (-t*a) := by rw [rpow_def_of_pos (exp_pos _),log_exp]
  rw [one_rpow,mul_one,mul_rpow hz (exp_nonneg _),ex] at hAM
  have hprod := mul_le_mul_of_nonneg_right hAM (exp_nonneg (a*t))
  rw [mul_assoc,←exp_add,show -t*a+a*t=0 by ring,exp_zero,mul_one] at hprod
  have hcl : -t+a*t= -log a := by dsimp [t]; field_simp [hA.ne']; ring
  have hmul : a*exp (-log a)=1 := by rw [exp_neg,exp_log ha,mul_inv_cancel₀ ha.ne']
  have htr : (a*(z*exp (-t))+(1-a)*1)*exp (a*t)=z+(1-a)*exp (a*t) := by
    calc
      _ = z*(a*(exp (-t)*exp (a*t)))+(1-a)*exp (a*t) := by ring
      _ = _ := by rw [← exp_add,hcl,hmul,mul_one]
  rw [htr] at hprod
  have hlog := log_le_symmetric_secant ha ha1
  have hh : 0≤(1+a)/(2*(1-a)) := by positivity
  have hnorm := mul_le_mul_of_nonneg_left hlog hh
  have h₁ : ((1+a)/(2*(1-a)))*log a = a*t + log a/2 := by dsimp [t]; field_simp [hA.ne']; ring
  have h₂ : ((1+a)/(2*(1-a)))*(-2*(1-a)/(1+a)) = -1 := by
    field_simp [hA.ne',show 1+a≠0 by positivity]
    <;> ring
  rw [h₁,h₂] at hnorm
  have hs : exp (log a/2)=sqrt a := by
    rw [sqrt_eq_rpow, rpow_def_of_pos ha]
    ring_nf
  have he : exp (a*t)*sqrt a≤exp (-1) := by
    rw [← hs,← exp_add]
    exact exp_le_exp.mpr hnorm
  have hd : exp (a*t)≤exp (-1)/sqrt a := (le_div_iff₀ hS).2 he
  have hz0 : z^a-z≤(1-a)*exp (-1)/sqrt a := by
    calc
      z^a-z ≤ (1-a)*exp (a*t) := by linarith only [hprod]
      _ ≤ _ := by simpa only [mul_div_assoc] using (mul_le_mul_of_nonneg_left hd hA.le)
  refine hz0.trans ?_
  apply (div_le_iff₀ hS).2
  have hh : (2*exp (-1)*(1/sqrt a-1))*sqrt a=2*exp (-1)*(1-sqrt a) := by
    field_simp [hS.ne']
  rw [hh]
  have hA' : 1-a≤2*(1-sqrt a) := by
    nlinarith [sq_sqrt ha.le,sq_nonneg (sqrt a-1)]
  have hp := mul_le_mul_of_nonneg_left hA' (exp_nonneg (-1))
  nlinarith only [hp]

#print axioms single_atom_tilt_sharp_excess
end BinomialAngularKL



namespace BinomialAngularKL
open Real

/-- Sharpness needs no limiting probability argument: already the
single-trial success probability (e^{-1}) gives the lower constant. -/
theorem one_atom_excess_coefficient_ge {C : ℝ}
    (h : ∀ a : ℝ, 0<a → a<1 →
       (exp (-1))^a-exp (-1) ≤ C*(1/sqrt a-1)) :
    2*exp (-1) ≤ C := by
  let z := exp (-1)
  have hz : 0<z := exp_pos _
  by_contra! hc
  let d := min (1/2:ℝ) ((2*z-C)/(6*z))
  have hd : 0<d := lt_min (by norm_num) (div_pos (by exact sub_pos.mpr hc) (by positivity))
  have hd1 : d≤1/2 := min_le_left _ _
  have hd2 : d≤(2*z-C)/(6*z) := min_le_right _ _
  have hD : d*(6*z)≤2*z-C := (le_div_iff₀ (by positivity)).1 hd2
  let q := 1-d
  have hq : 0<q := by dsimp [q]; linarith
  have hq1 : q<1 := by dsimp [q]; linarith
  have hQ : sqrt (q^2)=q := by rw [sqrt_sq_eq_abs,abs_of_pos hq]
  have up := h (q^2) (by positivity) (by nlinarith)
  have hpow : z^(q^2)=z*exp (1-q^2) := by
    rw [rpow_def_of_pos hz]
    dsimp [z]
    rw [log_exp,←exp_add]
    congr 1
    ring
  change z^(q^2)-z ≤ C*(1/sqrt (q^2)-1) at up
  rw [hpow,hQ] at up
  have lo : z*(1-q^2)≤z*exp (1-q^2)-z := by
    have hx := mul_le_mul_of_nonneg_left (add_one_le_exp (1-q^2)) hz.le
    linarith only [hx]
  have hmul := mul_le_mul_of_nonneg_right (lo.trans up) hq.le
  have e1 : (C*(1/q-1))*q=C*(1-q) := by field_simp [hq.ne']
  have e2 : (z*(1-q^2))*q=(z*q*(1+q))*(1-q) := by ring
  rw [e1,e2] at hmul
  have f : z*q*(1+q)≤C := le_of_mul_le_mul_right hmul (sub_pos.2 hq1)
  dsimp [q] at f
  have hnon := mul_nonneg hz.le (sq_nonneg d)
  nlinarith only [hc,hD,hnon,f]

#print axioms one_atom_excess_coefficient_ge
end BinomialAngularKL



namespace BinomialAngularKL
open Real
open scoped BigOperators

private theorem tiltedTop_exact {n : ℕ} (hn : 0<n) {p x : ℝ} (hp : 0<p) (hp1 : p<1) :
    tiltedTerm n p x n = (p^n:ℝ)^(1-x) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  rw [tiltedTerm_eq hn le_rfl hp hp1,div_self hnR.ne',bernKL_one hp hp1,Nat.sub_self]
  have hb : binMass 1 n 0=1 := by simp [binMass]
  rw [hb,one_mul,Real.rpow_def_of_pos (pow_pos hp _),Real.log_pow]
  congr 1
  ring

/-- The exact upper-tail IV.2 claim when the strict tail consists of
just the final count. This includes every one-trial binomial and, for
all sample sizes, the high-frequency endpoint regime. -/
theorem agrawal_IV2_upper_single_atom {n : ℕ} (hn : 0<n) {p x : ℝ}
    (hp : 0<p) (hp1 : p<1) (hx : 0≤x) (hx1 : x<1)
    (hnear : (n:ℝ)-1≤p*n) :
    completeTailMoment n p x (fun k : ℕ => p*n < (k:ℝ)) ≤ 1/sqrt (1-x) := by
  classical
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have htop : p*(n:ℝ)<n := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hp1 hnR
  have hex :
      completeTailMoment n p x (fun k : ℕ => p*n < (k:ℝ)) =
        1+(tiltedTerm n p x n-countMass n p n) := by
    unfold completeTailMoment
    have hd (k : ℕ) (hk : k ∈ Finset.range (n+1)) :
        (if p*(n:ℝ)<(k:ℝ) then tiltedTerm n p x k else binMass p k (n-k)) =
          countMass n p k+(if k=n then tiltedTerm n p x n-countMass n p n else 0) := by
      by_cases hkn : k=n
      · subst k
        simp [htop]
      · have hKN : k+1≤n := by have := Finset.mem_range.mp hk; omega
        have hKR : (k:ℝ)+1≤n := by exact_mod_cast hKN
        have hKP : ¬(p*(n:ℝ)<(k:ℝ)) := by linarith
        simp [hkn,hKP,countMass]
    calc
      _ = ∑ k ∈ Finset.range (n+1),
          (countMass n p k+(if k=n then tiltedTerm n p x n-countMass n p n else 0)) :=
        Finset.sum_congr rfl hd
      _ = _ := by rw [Finset.sum_add_distrib,countMass_sum,Finset.sum_ite_eq']; simp
  rw [hex,tiltedTop_exact hn hp hp1]
  have hmass : countMass n p n=p^n := by simp [countMass,binMass]
  rw [hmass,←add_sub_assoc]
  exact single_atom_tilt_one_sided (pow_nonneg hp.le _) (sub_pos.2 hx1) (by linarith)



/-- The exact upper-tail IV.2 claim when the strict tail consists of
just the final count. This includes every one-trial binomial and, for
all sample sizes, the high-frequency endpoint regime. -/
theorem agrawal_IV2_upper_single_atom_sharp {n : ℕ} (hn : 0<n) {p x : ℝ}
    (hp : 0<p) (hp1 : p<1) (hx : 0≤x) (hx1 : x<1)
    (hnear : (n:ℝ)-1≤p*n) :
    completeTailMoment n p x (fun k : ℕ => p*n < (k:ℝ)) ≤ 1+(2*exp (-1))*(1/sqrt (1-x)-1) := by
  classical
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have htop : p*(n:ℝ)<n := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hp1 hnR
  have hex :
      completeTailMoment n p x (fun k : ℕ => p*n < (k:ℝ)) =
        1+(tiltedTerm n p x n-countMass n p n) := by
    unfold completeTailMoment
    have hd (k : ℕ) (hk : k ∈ Finset.range (n+1)) :
        (if p*(n:ℝ)<(k:ℝ) then tiltedTerm n p x k else binMass p k (n-k)) =
          countMass n p k+(if k=n then tiltedTerm n p x n-countMass n p n else 0) := by
      by_cases hkn : k=n
      · subst k
        simp [htop]
      · have hKN : k+1≤n := by have := Finset.mem_range.mp hk; omega
        have hKR : (k:ℝ)+1≤n := by exact_mod_cast hKN
        have hKP : ¬(p*(n:ℝ)<(k:ℝ)) := by linarith
        simp [hkn,hKP,countMass]
    calc
      _ = ∑ k ∈ Finset.range (n+1),
          (countMass n p k+(if k=n then tiltedTerm n p x n-countMass n p n else 0)) :=
        Finset.sum_congr rfl hd
      _ = _ := by rw [Finset.sum_add_distrib,countMass_sum,Finset.sum_ite_eq']; simp
  rw [hex,tiltedTop_exact hn hp hp1]
  have hmass : countMass n p n=p^n := by simp [countMass,binMass]
  rw [hmass,←add_sub_assoc]
  have hs := single_atom_tilt_sharp_excess (z:=p^n) (pow_nonneg hp.le _) (sub_pos.2 hx1) (by linarith : 1-x≤1)
  linarith only [hs]

#print axioms agrawal_IV2_upper_single_atom
#print axioms agrawal_IV2_upper_single_atom_sharp
end BinomialAngularKL
