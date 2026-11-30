namespace AgrawalIV1

open Real BinomialAngularKL BigOperators

noncomputable def normalAllEnvelope (b h t : ℝ) : ℝ :=
  normalGauss b t + h*(positiveGaussianMoment 1 (b/2) (-t) +
    (1/12)*positiveGaussianMoment 1 (3*b/8) t + (b/2)*positiveGaussianMoment 3 (3*b/8) t)

private theorem normalAllEnvelope_nonneg {b h t : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h) :
    0 ≤ normalAllEnvelope b h t := by
  unfold normalAllEnvelope normalGauss
  exact add_nonneg (exp_nonneg _) (mul_nonneg hh
    (add_nonneg (add_nonneg (positiveGaussianMoment_nonneg _ _ _)
      (mul_nonneg (by norm_num) (positiveGaussianMoment_nonneg _ _ _)))
      (mul_nonneg (by positivity) (positiveGaussianMoment_nonneg _ _ _))))

theorem normalAllEnvelope_sum {b h shift : ℝ} {n : ℕ} (hb : 0 < b) (hh : 0 ≤ h) :
    sqrt b * (h * (∑ k ∈ Finset.range (n+1), normalAllEnvelope b h (shift+(k:ℝ)*h))) /
       sqrt (2*π) ≤ 1 + b*h^2/5 + (52/45)*h/sqrt b + (13/15)*h^2 := by
  have hbase := gaussian_midpoint_grid_normalized (n:=n+1) (a:=shift-h/2) hb hh
  have hk (k : ℕ) : shift-h/2+(k:ℝ)*h+h/2 = shift+(k:ℝ)*h := by ring
  simp_rw [hk] at hbase
  have hcorr := normalCorrection_lattice (n:=n) (a:=shift) hb hh
  have hπ : 0 < sqrt (2*π) := by positivity
  have hright : 0 ≤ (26/9:ℝ)/sqrt b+(13/6)*h := by positivity
  have hm := mul_le_mul_of_nonneg_left hcorr (show 0 ≤ h/sqrt (2*π) by positivity)
  have hn := mul_le_mul_of_nonneg_left normalizing_constant_le
    (show 0 ≤ h*((26/9:ℝ)/sqrt b+(13/6)*h) by positivity)
  unfold normalAllEnvelope
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hexact : h*((26/9:ℝ)/sqrt b+(13/6)*h)*(2/5) =
      (52/45)*h/sqrt b + (13/15)*h^2 := by ring
  ring_nf at hbase hm hn hexact ⊢
  linarith only [hbase,hm,hn,hexact]

private theorem normalWeight_inside_window {p b : ℝ} {k l : ℕ} (hp : 0 < p) (hp' : p ≤ 1/2)
    (hk : 0 < k) (hl : 0 < l) (hb : 0 ≤ b)
    (hu : |(k:ℝ)/((k:ℝ)+l)-p| ≤ p*(1-p)/3) :
    let N : ℝ := (k:ℝ)+l
    let s := sqrt (N*(p*(1-p)))
    let t := ((k:ℝ)-N*p)/s
    normalWeight p b k l ≤ normalAllEnvelope b (1/s) t := by
  let N : ℝ := (k:ℝ)+l
  let u : ℝ := (k:ℝ)/N
  let v := p*(1-p)
  let s := sqrt (N*v)
  let t := ((k:ℝ)-N*p)/s
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have hN : 0 < N := by dsimp [N]; positivity
  have hv : 0 < v := mul_pos hp (by linarith)
  have hs : 0 < s := sqrt_pos.2 (mul_pos hN hv)
  have hsig : s^2 = N*v := sq_sqrt (by positivity)
  have hcoord : u-p = (v/s)*t := by
    dsimp only [u,t]
    field_simp [hN.ne',hs.ne']
    rw [hsig]
    ring
  have hT : |u-p| ≤ v/3 := hu
  change normalWeight p b k l ≤ normalAllEnvelope b (1/s) t
  rcases le_total t 0 with ht | ht
  · let r := (-t)/s
    have hr : 0 ≤ r := div_nonneg (neg_nonneg.mpr ht) hs.le
    have he : u = p-v*r := by dsimp [r]; linarith [show v*(-t/s) = -((v/s)*t) by ring]
    have hU : u-p ≤ 0 := by rw [hcoord]; exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hv.le hs.le) ht
    have hr' : r ≤ 1/3 := by
      rw [abs_of_nonpos hU] at hT
      apply (le_of_mul_le_mul_left _ hv)
      linarith [show v*r = -(u-p) by linarith]
    have hsr : s*r = -t := by dsimp [r]; field_simp
    have hh := normalWeight_left hp hp' hk hl hb hr hr' he
    change normalWeight p b k l ≤ exp (-(b*(s*r)^2/2)) + r*exp (-(b*(s*r)^2/2)) at hh
    rw [hsr,neg_sq] at hh
    unfold normalAllEnvelope normalGauss positiveGaussianMoment gaussianMoment
    rw [max_eq_left ht, max_eq_right (neg_nonneg.mpr ht)]
    simp only [pow_one,zero_mul,mul_zero,zero_pow (by norm_num : (3:ℕ) ≠ 0), add_zero]
    have hmatch : r*exp (-(b*t^2/2)) = (1/s)*((-t)*exp (-(b/2)*(-t)^2)) := by
      rw [neg_sq, show -(b/2)*t^2 = -(b*t^2/2) by ring]
      dsimp [r]
      ring
    rwa [← hmatch]
  · let r := t/s
    have hr : 0 ≤ r := div_nonneg ht hs.le
    have he : u = p+v*r := by dsimp [r]; linarith [show v*(t/s) = (v/s)*t by ring]
    have hU : 0 ≤ u-p := by rw [hcoord]; exact mul_nonneg (div_nonneg hv.le hs.le) ht
    have hr' : r ≤ 1/3 := by
      rw [abs_of_nonneg hU] at hT
      apply le_of_mul_le_mul_left _ hv
      linarith [show v*r = u-p by linarith]
    have hsr : s*r = t := by dsimp [r]; field_simp
    have hh := normalWeight_right hp hp' hk hl hb hr hr' he
    change normalWeight p b k l ≤
      exp (-(b*(s*r)^2/2)) + (r/12+(b*(s*r)^2/2)*r)*exp (-(3*(b*(s*r)^2/2)/4)) at hh
    rw [hsr] at hh
    unfold normalAllEnvelope normalGauss positiveGaussianMoment gaussianMoment
    rw [max_eq_left (neg_nonpos.mpr ht),max_eq_right ht]
    simp only [pow_one,zero_mul,zero_add]
    rw [show -(3*b/8)*t^2 = -(3*(b*t^2/2)/4) by ring]
    convert hh using 1
    dsimp [r]
    ring

#print axioms normalAllEnvelope_sum
#print axioms normalWeight_inside_window
end AgrawalIV1

namespace AgrawalIV1

open Real BinomialAngularKL BigOperators

noncomputable def normalBinomialTerm (n : ℕ) (p b : ℝ) (k : ℕ) : ℝ :=
  countMass n p k * exp ((1-b)*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p))

/-- The complete high-variance branch of Agrawal's IV.1, prior to reflection. -/
theorem normal_binomial_mgf_half {n : ℕ} {p b : ℝ} (hn : 0 < n)
    (hp : 0 < p) (hp' : p ≤ 1/2) (hb : 1/6 ≤ b) (hb' : b ≤ 7/8)
    (hσ : 20 ≤ sqrt ((n:ℝ)*(p*(1-p)))) :
    (∑ k ∈ Finset.range (n+1), normalBinomialTerm n p b k) ≤ 2/sqrt b-1 := by
  let N : ℝ := n
  let v := p*(1-p)
  let s := sqrt (N*v)
  let h := 1/s
  let shift := -N*p/s
  let C := sqrt (2*π)*s
  let I : ℕ → Prop := fun k => |(k:ℝ)/N-p| < v/3
  classical
  let S := Finset.range (n+1)
  let A := S.filter I
  let B := S.filter (fun k => ¬ I k)
  let f := normalBinomialTerm n p b
  let G := fun k : ℕ => normalAllEnvelope b h (shift+(k:ℝ)*h)
  have hN : 0 < N := by dsimp only [N]; exact_mod_cast hn
  have hp1 : p < 1 := by linarith
  have hv : 0 < v := mul_pos hp (sub_pos.mpr hp1)
  have hs : 0 < s := sqrt_pos.2 (mul_pos hN hv)
  have hss : s^2=N*v := sq_sqrt (by positivity)
  have hb0 : 0 < b := by linarith
  have hbs := sqrt_pos.2 hb0
  have hb1 : b ≤ 1 := by linarith
  have hhh : 0 < h := by dsimp [h]; positivity
  have hπ : 0 < sqrt (2*π) := by positivity
  have hC : 0 < C := mul_pos hπ hs
  have hff (k : ℕ) : 0 ≤ f k := mul_nonneg
    (countMass_nonneg n k hp.le hp1.le) (exp_nonneg _)
  have hfG (k : ℕ) (hk : k ∈ A) : C*f k ≤ G k := by
    have hkS : k ∈ S := (Finset.mem_filter.1 hk).1
    have hki : |(k:ℝ)/N-p| < v/3 := (Finset.mem_filter.1 hk).2
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hkS)
    have hk0 : 0 < k := by
      by_contra! hneg
      have hzero : k=0 := by omega
      rw [hzero,Nat.cast_zero,zero_div,zero_sub,abs_neg,abs_of_pos hp] at hki
      dsimp [v] at hki
      nlinarith [sq_nonneg p]
    have hkl : 0 < n-k := by
      by_contra! hneg
      have hequal : k=n := by omega
      have H : (k:ℝ)/N=1 := by rw [hequal]; exact div_self hN.ne'
      rw [H,abs_of_nonneg (show 0 ≤ 1-p by linarith)] at hki
      dsimp [v] at hki
      nlinarith [sq_nonneg (1-p)]
    have hc : (k:ℝ)+(↑(n-k):ℝ)=N := by dsimp [N]; rw [Nat.cast_sub hkn]; ring
    have H := normalWeight_inside_window hp hp' hk0 hkl hb0.le (by rw [hc]; exact hki.le)
    dsimp only at H
    unfold normalWeight at H
    dsimp only at H
    rw [hc] at H
    change C*f k ≤ normalAllEnvelope b (1/s) (shift+(k:ℝ)*h)
    unfold f normalBinomialTerm countMass C
    rw [show shift+(k:ℝ)*h=((k:ℝ)-N*p)/s by dsimp [shift,h]; ring]
    simpa only [N,s,v,mul_assoc] using H
  have hsumG : C*(∑ k ∈ A, f k) ≤ ∑ k ∈ S, G k := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun k hk => hfG k hk).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => normalAllEnvelope_nonneg hb0.le hhh.le))
  have hnormal : sqrt b*(∑ k ∈ A, f k) ≤
      1+b*h^2/5+(52/45)*h/sqrt b+(13/15)*h^2 := by
    have hL := mul_le_mul_of_nonneg_left hsumG
      (show 0 ≤ sqrt b*h/sqrt (2*π) by positivity)
    have hc : (sqrt b*h/sqrt (2*π))*C = sqrt b := by
      dsimp [C,h]
      field_simp [hπ.ne',hs.ne']
    rw [← mul_assoc,hc] at hL
    exact hL.trans (by
      have H := normalAllEnvelope_sum (shift:=shift) (n:=n) hb0 hhh.le
      change sqrt b*(h*(∑ k ∈ S,G k))/sqrt (2*π) ≤ _ at H
      convert H using 1
      ring)
  have hB : ∑ k ∈ B, f k ≤ (2/b)*exp (-b*(s^2/24)) := by
    have hsubset : B ⊆ S.filter (fun k => s^2/24 ≤ N*bernKL ((k:ℝ)/N) p) := by
      intro k hk
      have hkS := (Finset.mem_filter.1 hk).1
      have hnot : ¬ |(k:ℝ)/N-p| < v/3 := (Finset.mem_filter.1 hk).2
      have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hkS)
      have hreal : (k:ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hkn
      have h0 : 0 ≤ (k:ℝ)/N := by positivity
      have h1 : (k:ℝ)/N ≤ 1 := (div_le_one hN).2 hreal
      have hkl := normalKL_outside_window hp hp' h0 h1 (le_of_not_gt hnot)
      refine Finset.mem_filter.2 ⟨hkS,?_⟩
      rw [hss,show N*v/24=N*(v/24) by ring]
      exact mul_le_mul_of_nonneg_left hkl hN.le
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun k _ _ => hff k)).trans
      (binomial_tilt_tail_le (L:=s^2/24) hn hp hp1 hb0 hb1)
  have htail : sqrt b*(∑ k ∈ B, f k) ≤ 2*exp (-(b*s^2/24))/sqrt b := by
    have H := mul_le_mul_of_nonneg_left hB hbs.le
    refine H.trans_eq ?_
    have hbS := sq_sqrt hb0.le
    generalize sqrt b = z at H hbS hbs ⊢
    rw [show -b*(s^2/24)=-(b*s^2/24) by ring]
    have hcz : z*(2/b)=2/z := by rw [← hbS]; field_simp [hbs.ne']
    rw [← mul_assoc,hcz]
    ring
  have hsplit : (∑ k ∈ A, f k)+(∑ k ∈ B, f k) = ∑ k ∈ S, f k :=
    Finset.sum_filter_add_sum_filter_not S I f
  have hnorm : sqrt b*(∑ k ∈ S, f k) ≤ 1+normalError s b 0 2 := by
    have H := add_le_add hnormal htail
    rw [← mul_add,hsplit] at H
    refine H.trans_eq ?_
    unfold normalError
    dsimp [h]
    field_simp [hbs.ne',hs.ne']
    ring
  have hfinal := hnorm.trans (add_le_add_right (normal_budget_two_sided hσ hb hb') 1)
  apply (le_of_mul_le_mul_left _ hbs)
  have htarget : sqrt b*(2/sqrt b-1) = 2-sqrt b := by field_simp [hbs.ne']
  rw [htarget]
  linarith only [hfinal]

theorem normal_binomial_mgf {n : ℕ} {p b : ℝ} (hn : 0 < n)
    (hp : 0 < p) (hp1 : p < 1) (hb : 1/6 ≤ b) (hb' : b ≤ 7/8)
    (hσ : 20 ≤ sqrt ((n:ℝ)*(p*(1-p)))) :
    (∑ k ∈ Finset.range (n+1), normalBinomialTerm n p b k) ≤ 2/sqrt b-1 := by
  by_cases h : p ≤ 1/2
  · exact normal_binomial_mgf_half hn hp h hb hb' hσ
  have hq : 0 < 1-p := sub_pos.mpr hp1
  have hq2 : 1-p ≤ 1/2 := by linarith
  have hσq : 20 ≤ sqrt ((n:ℝ)*((1-p)*(1-(1-p)))) := by
    convert hσ using 3
    ring
  have H := normal_binomial_mgf_half hn hq hq2 hb hb' hσq
  refine le_trans ?_ H
  rw [← Finset.sum_range_reflect (normalBinomialTerm n (1-p) b)]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
  rw [Nat.add_sub_cancel]
  unfold normalBinomialTerm
  rw [reflect_frequency hn hkn, bernKL_reflect, countMass_reflect hkn]

/-- Agrawal Conjecture IV.1 in the high-variance middle-rate regime,
written directly with its original tilt parameter. -/
theorem agrawal_IV1_normal {n : ℕ} {p x : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hx : 1/8 ≤ x) (hx' : x ≤ 5/6)
    (hσ : 20 ≤ sqrt ((n:ℝ)*(p*(1-p)))) :
    (∑ k ∈ Finset.range (n+1), countMass n p k *
      exp (x*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p))) ≤ 2/sqrt (1-x)-1 := by
  have hn : 0 < n := by
    by_contra! h
    have hz : n=0 := by omega
    rw [hz] at hσ
    norm_num at hσ
  have hp0 : 0 < p := by
    by_contra! h
    have hz : p=0 := le_antisymm h hp
    rw [hz] at hσ
    norm_num at hσ
  have hp1 : p < 1 := by
    by_contra! h
    have hz : p=1 := le_antisymm hp' h
    rw [hz] at hσ
    norm_num at hσ
  simpa only [normalBinomialTerm, sub_sub_cancel] using
    normal_binomial_mgf (b:=1-x) hn hp0 hp1 (by linarith) (by linarith) hσ

#print axioms agrawal_IV1_normal
#print axioms normal_binomial_mgf_half
#print axioms normal_binomial_mgf
end AgrawalIV1
