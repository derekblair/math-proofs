namespace AgrawalIV1

open Real BinomialAngularKL BigOperators

noncomputable def binomialProb (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (n.choose k:ℝ)*p^k*(1-p)^(n-k)

private theorem binomialProb_eq_countMass {n k : ℕ} (hk : k ≤ n) (p : ℝ) :
    binomialProb n p k = countMass n p k := by
  unfold binomialProb countMass binMass
  rw [Nat.add_sub_of_le hk]

private theorem binomialProb_zero (p : ℝ) (n : ℕ) :
    binomialProb (n+1) p 0 = (1-p)*binomialProb n p 0 := by
  simp [binomialProb,pow_succ,mul_comm]

private theorem binomialProb_succ (p : ℝ) {n k : ℕ} (hk : k ≤ n) :
    binomialProb (n+1) p (k+1) =
      (1-p)*binomialProb n p (k+1)+p*binomialProb n p k := by
  rcases eq_or_lt_of_le hk with he | hk'
  · subst k
    have hz : n.choose (n+1)=0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _)
    simp [binomialProb,hz,pow_succ,mul_comm]
  · unfold binomialProb
    rw [Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, Nat.cast_add,
      show n-k=(n-(k+1))+1 by omega, pow_succ p, pow_succ (1-p)]
    ring

/-- Derive the actual count law of the Bernoulli operator from Pascal's recurrence. -/
theorem bernRepeat_eq_binomial_counts (p : ℝ) (g : ℕ → ℝ) (n a : ℕ) :
    bernRepeat p g n a = ∑ k ∈ Finset.range (n+1), (countMass n p k*g (a+k)) := by
  have H (n a : ℕ) :
      bernRepeat p g n a = ∑ k ∈ Finset.range (n+1), (binomialProb n p k*g (a+k)) := by
    induction n generalizing a with
    | zero => simp [bernRepeat,binomialProb]
    | succ n ih =>
      simp only [bernRepeat,bernStep,ih]
      rw [Finset.sum_range_succ' (fun k => binomialProb (n+1) p k*g (a+k)) (n+1)]
      simp only [binomialProb_zero]
      have hstep : (∑ k ∈ Finset.range (n+1), (binomialProb (n+1) p (k+1)*g (a+(k+1)))) =
          (1-p)*(∑ k ∈ Finset.range (n+1), (binomialProb n p (k+1)*g (a+(k+1))))+
          p*(∑ k ∈ Finset.range (n+1), (binomialProb n p k*g (a+1+k))) := by
        rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k hk
        rw [binomialProb_succ p (Nat.le_of_lt_succ (Finset.mem_range.1 hk)),
          show a+1+k=a+(k+1) by omega]
        ring
      rw [hstep]
      have hz : binomialProb n p (n+1)=0 := by
        unfold binomialProb
        rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _),Nat.cast_zero,zero_mul,zero_mul]
      have he : (∑ k ∈ Finset.range (n+1), (binomialProb n p (k+1)*g (a+(k+1)))) +
          binomialProb n p 0*g a =
          ∑ k ∈ Finset.range (n+1), (binomialProb n p k*g (a+k)) := by
        rw [Finset.sum_range_succ,hz,zero_mul,add_zero]
        rw [Finset.sum_range_succ']
        simp [Nat.add_zero,add_comm,Nat.add_comm]
      rw [show a+0=a by omega]
      rw [← he]
      ring
  rw [H]
  apply Finset.sum_congr rfl
  intro k hk
  rw [binomialProb_eq_countMass (Nat.le_of_lt_succ (Finset.mem_range.1 hk)) p]

/-- The finite binomial centered second moment. -/
theorem binomial_count_variance (n : ℕ) (p : ℝ) :
    (∑ k ∈ Finset.range (n+1), (countMass n p k*((k:ℝ)-(n:ℝ)*p)^2)) =
      (n:ℝ)*p*(1-p) := by
  have H (n a : ℕ) (q : ℝ) : bernRepeat p (fun k : ℕ => ((k:ℝ)-q)^2) n a =
      ((a:ℝ)+(n:ℝ)*p-q)^2+(n:ℝ)*p*(1-p) := by
    induction n generalizing a with
    | zero => simp [bernRepeat]
    | succ n ih => simp only [bernRepeat,bernStep,ih,Nat.cast_succ]; push_cast; ring
  have h := H n 0 ((n:ℝ)*p)
  rw [bernRepeat_eq_binomial_counts] at h
  simpa using h

/-- Binomial lower cubic inherits the sharp Poisson cap. -/
theorem binomial_count_cubic_le {n : ℕ} {p : ℝ} (hn : 0 < n) (hp : 0 < p) (hp' : p ≤ 1) :
    let q := (n:ℝ)*p
    (∑ k ∈ Finset.range (n+1), (countMass n p k*(max 0 (q-(k:ℝ)))^3))/q^2 ≤ 37/100 := by
  let q := (n:ℝ)*p
  have hqr : 0 < q := mul_pos (by exact_mod_cast hn) hp
  have hK : ∀ ⦃j⦄, ⌈q⌉₊ ≤ j → lowerCubicTest q j=0 := fun _ hj =>
    lowerCubicTest_eventually_zero q _ hj
  have H := bernRepeat_le_poisson hp.le hp' hK (lowerCubicTest_discreteConvex q) n 0
  rw [bernRepeat_eq_binomial_counts,poissonTest_eq_tsum hK] at H
  simp only [Nat.zero_add,lowerCubicTest] at H
  exact (div_le_div_of_nonneg_right H (sq_nonneg q)).trans
    ((poisson_lower_cubic_sharp hqr).trans exp_neg_one_le_cubic_cap)

#print axioms bernRepeat_eq_binomial_counts
#print axioms binomial_count_variance
#print axioms binomial_count_cubic_le
end AgrawalIV1

namespace AgrawalIV1

open Real BinomialAngularKL BigOperators

private theorem entropyAtom_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ entropyAtom z := by
  rcases eq_or_lt_of_le hz with hzero | h
  · rw [← hzero]
    norm_num [entropyAtom]
  have hlog := log_le_sub_one_of_pos (inv_pos.2 h)
  rw [Real.log_inv] at hlog
  have HH := mul_le_mul_of_nonneg_left hlog hz
  rw [mul_sub,mul_inv_cancel₀ h.ne',mul_one] at HH
  unfold entropyAtom
  nlinarith only [HH]

private theorem entropyAtom_scaled_le {q k : ℝ} (hq : 0 < q) (hk : 0 ≤ k) :
    q*entropyAtom (k/q) ≤ (k-q)^2/(2*q)+(max 0 (q-k))^3/(2*q^2) := by
  apply (mul_le_mul_of_nonneg_left (entropyAtom_le_quadratic_cubic (div_nonneg hk hq.le))
    hq.le).trans_eq
  have he : max 0 (1-k/q) = (max 0 (q-k))/q := by
    rcases le_total k q with h | h
    · have H : 0 ≤ 1-k/q := sub_nonneg.2 ((div_le_one hq).2 h)
      rw [max_eq_right H,max_eq_right (sub_nonneg.2 h)]
      field_simp
    · have H : 1 ≤ k/q := (le_div_iff₀ hq).2 (by linarith)
      rw [max_eq_left (sub_nonpos.2 H),max_eq_left (sub_nonpos.2 h),zero_div]
  rw [he]
  field_simp [hq.ne']
  <;> ring

private theorem count_mean_entropy_atom_le {n : ℕ} {p : ℝ} (hn : 0 < n) (hp : 0 < p) (hp' : p ≤ 1) :
    let q := (n:ℝ)*p
    (∑ k ∈ Finset.range (n+1), (countMass n p k*(q*entropyAtom ((k:ℝ)/q)))) ≤
      (1-p)/2+37/200 := by
  let q := (n:ℝ)*p
  have hq : 0 < q := mul_pos (by exact_mod_cast hn) hp
  change (∑ k ∈ Finset.range (n+1), (countMass n p k*(q*entropyAtom ((k:ℝ)/q)))) ≤ _
  have H := Finset.sum_le_sum (s:=Finset.range (n+1))
    (fun k _ => mul_le_mul_of_nonneg_left (entropyAtom_scaled_le hq (Nat.cast_nonneg k))
      (countMass_nonneg n k hp.le hp'))
  simp_rw [mul_add,← mul_div_assoc,Finset.sum_add_distrib,← Finset.sum_div] at H
  have hV : (∑ k ∈ Finset.range (n+1), (countMass n p k*((k:ℝ)-q)^2)) / (2*q) = (1-p)/2 := by
    rw [binomial_count_variance]
    change q*(1-p)/(2*q)=(1-p)/2
    field_simp
  have hK := binomial_count_cubic_le hn hp hp'
  change (∑ k ∈ Finset.range (n+1), (countMass n p k*(max 0 (q-(k:ℝ)))^3))/q^2 ≤ 37/100 at hK
  have hK' : (∑ k ∈ Finset.range (n+1), (countMass n p k*(max 0 (q-(k:ℝ)))^3))/(2*q^2) ≤ 37/200 := by
    rw [show 2*q^2=q^2*2 by ring,← div_div]
    linarith only [hK]
  rw [hV] at H
  exact H.trans (add_le_add_right hK' _)

private theorem countKL_entropy_atoms {n : ℕ} {p : ℝ} (hn : 0 < n) (hp : 0 < p) (hp1 : p < 1)
    (k : ℕ) :
    let N : ℝ := n
    let q := N*p
    let r := N*(1-p)
    N*bernKL ((k:ℝ)/N) p = q*entropyAtom ((k:ℝ)/q)+r*entropyAtom ((N-(k:ℝ))/r) := by
  let N : ℝ := n
  let q := N*p
  let r := N*(1-p)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast hn
  have hq : 0 < q := mul_pos hN hp
  have hr : 0 < r := mul_pos hN (sub_pos.mpr hp1)
  have h1 : ((k:ℝ)/N)/p=(k:ℝ)/q := by dsimp [q]; rw [div_div]
  have h2 : (1-(k:ℝ)/N)/(1-p)=(N-(k:ℝ))/r := by
    dsimp [r]
    field_simp [hN.ne', (sub_pos.mpr hp1).ne']
  have hq0 : q*((k:ℝ)/q) = (k:ℝ) := by field_simp
  have hr0 : r*((N-(k:ℝ))/r) = N-(k:ℝ) := by field_simp
  have hNk : N*((k:ℝ)/N)=(k:ℝ) := by field_simp
  have hNl : N*(1-(k:ℝ)/N)=N-(k:ℝ) := by linarith [hNk]
  change N*bernKL ((k:ℝ)/N) p = q*entropyAtom ((k:ℝ)/q)+r*entropyAtom ((N-(k:ℝ))/r)
  have e1 : q*entropyAtom ((k:ℝ)/q) = (k:ℝ)*log ((k:ℝ)/q)-(k:ℝ)+q := by
    unfold entropyAtom
    rw [mul_add,mul_sub,←mul_assoc,hq0,mul_one]
  have e2 : r*entropyAtom ((N-(k:ℝ))/r) = (N-(k:ℝ))*log ((N-(k:ℝ))/r)-(N-(k:ℝ))+r := by
    unfold entropyAtom
    rw [mul_add,mul_sub,←mul_assoc,hr0,mul_one]
  rw [e1,e2]
  unfold bernKL
  rw [h1,h2,mul_add,←mul_assoc,hNk,←mul_assoc,hNl]
  have hS : q+r=N := by dsimp [q,r]; ring
  linarith only [hS]

/-- Uniform mean bound for the literal binomial KL deviance. -/
theorem binomial_mean_KL_le {n : ℕ} {p : ℝ} (hn : 0 < n) (hp : 0 < p) (hp1 : p < 1) :
    (∑ k ∈ Finset.range (n+1), (countMass n p k*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p))) ≤ 87/100 := by
  let q := (n:ℝ)*p
  let r := (n:ℝ)*(1-p)
  have Hq := count_mean_entropy_atom_le hn hp hp1.le
  have Hr := count_mean_entropy_atom_le hn (sub_pos.mpr hp1) (show 1-p ≤ 1 by linarith)
  have hr : (∑ k ∈ Finset.range (n+1), (countMass n p k*(r*entropyAtom (((n:ℝ)-(k:ℝ))/r)))) ≤
      p/2+37/200 := by
    have hr1 : (∑ k ∈ Finset.range (n+1), (countMass n p k*(r*entropyAtom (((n:ℝ)-(k:ℝ))/r)))) =
        ∑ k ∈ Finset.range (n+1), (countMass n (1-p) k*(r*entropyAtom ((k:ℝ)/r))) := by
      rw [← Finset.sum_range_reflect (fun k => countMass n (1-p) k*(r*entropyAtom ((k:ℝ)/r)))]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
      rw [Nat.add_sub_cancel,countMass_reflect hk',Nat.cast_sub hk']
    rw [hr1]
    exact Hr.trans_eq (by ring)
  simp_rw [countKL_entropy_atoms hn hp hp1,mul_add,Finset.sum_add_distrib]
  linarith only [Hq,hr]

/-- Complete small-tilt reduction to the single stronger anchor at x=1/4.
No moment or distributional comparison is left as a hypothesis. -/
theorem agrawal_IV1_small_from_midpoint {n : ℕ} {p x : ℝ} (hn : 0 < n)
    (hp : 0 < p) (hp1 : p < 1) (hx : 0 ≤ x) (hx' : x ≤ 1/8)
    (hmid : (∑ k ∈ Finset.range (n+1), (countMass n p k*
      exp (((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)/4))) ≤ 2/sqrt (3/4)-1) :
    (∑ k ∈ Finset.range (n+1), (countMass n p k*
      exp (x*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)))) ≤ 2/sqrt (1-x)-1 := by
  apply small_tilt_of_mean_midpoint (Finset.range (n+1)) hx hx'
  · exact fun k _ => countMass_nonneg n k hp.le hp1.le
  · intro k hk
    have hkn := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
    have hkN : (k:ℝ) ≤ (n:ℝ) := by exact_mod_cast hkn
    have hN : (0:ℝ) < n := by exact_mod_cast hn
    have h1 : 0 ≤ (k:ℝ)/((n:ℝ)*p) := by positivity
    have h2 : 0 ≤ ((n:ℝ)-(k:ℝ))/((n:ℝ)*(1-p)) :=
      div_nonneg (sub_nonneg.2 hkN) (mul_nonneg hN.le (sub_nonneg.2 hp1.le))
    rw [countKL_entropy_atoms hn hp hp1]
    exact add_nonneg (mul_nonneg (by positivity) (entropyAtom_nonneg h1))
      (mul_nonneg (by positivity) (entropyAtom_nonneg h2))
  · exact countMass_sum n p
  · exact binomial_mean_KL_le hn hp hp1
  · exact hmid

#print axioms binomial_mean_KL_le
#print axioms agrawal_IV1_small_from_midpoint
end AgrawalIV1

namespace AgrawalIV1

open Real BinomialAngularKL BigOperators

/-- The deterministic endpoints are exactly one at every tilt. -/
theorem binomial_mgf_deterministic {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : p=0 ∨ p=1) (x : ℝ) :
    (∑ k ∈ Finset.range (n+1), (countMass n p k*
      exp (x*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)))) = 1 := by
  rcases hp with rfl | rfl
  · rw [Finset.sum_eq_single 0]
    · simp [countMass,binMass,bernKL]
    · intro k _ hk
      simp [countMass,binMass,zero_pow hk]
    · intro h
      exact False.elim (h (Finset.mem_range.2 (by omega)))
  · rw [Finset.sum_eq_single n]
    · have hN : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      simp [countMass,binMass,bernKL,hN]
    · intro k hk hkn
      have hlt := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.1 hk)) hkn
      have hn0 : n-k ≠ 0 := (Nat.sub_pos_of_lt hlt).ne'
      simp [countMass,binMass,zero_pow hn0]
    · intro h
      exact False.elim (h (Finset.mem_range.2 (by omega)))

theorem agrawal_IV1_deterministic {n : ℕ} (hn : 0 < n) {p x : ℝ} (hp : p=0 ∨ p=1)
    (hx : 0 ≤ x) (hx' : x < 1) :
    (∑ k ∈ Finset.range (n+1), (countMass n p k*
      exp (x*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)))) ≤ 2/sqrt (1-x)-1 := by
  rw [binomial_mgf_deterministic hn hp]
  have hs : 0 < sqrt (1-x) := sqrt_pos.2 (by linarith)
  have h : sqrt (1-x) ≤ 1 := by
    simpa only [sqrt_one] using sqrt_le_sqrt (show 1-x ≤ (1:ℝ) by linarith)
  have h2 : (2:ℝ) ≤ 2/sqrt (1-x) := (le_div_iff₀ hs).2 (by linarith)
  linarith

#print axioms agrawal_IV1_deterministic
end AgrawalIV1
