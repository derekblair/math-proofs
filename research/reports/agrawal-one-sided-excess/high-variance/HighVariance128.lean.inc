
namespace AgrawalIV1
open Real Set
open scoped BigOperators

theorem normalHalfEnvelope_sum {b h shift : ℝ} {n : ℕ} (hb : 0<b) (hh : 0 ≤ h)
    (S : Finset ℕ) (hS : S ⊆ Finset.range (n+1))
    (hSign : (∀ k ∈ S, 0 ≤ shift+(k:ℝ)*h) ∨ (∀ k ∈ S, shift+(k:ℝ)*h ≤ 0)) :
    (sqrt b*h/sqrt (2*π))*(∑ k ∈ S, normalAllEnvelope b h (shift+(k:ℝ)*h)) ≤
      1/2 + b*h^2/10 + sqrt b*h/5 + (52/45)*h/sqrt b + (13/15)*h^2 := by
  classical
  let X (k : ℕ) := shift+(k:ℝ)*h
  let D := sqrt b*h/sqrt (2*π)
  let T := Finset.range (n+1)
  let c (k : ℕ) := positiveGaussianMoment 1 (b/2) (-X k) +
      (1/12)*positiveGaussianMoment 1 (3*b/8) (X k) +
      (b/2)*positiveGaussianMoment 3 (3*b/8) (X k)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hcc (k : ℕ) : 0 ≤ c k := by
    unfold c
    exact add_nonneg
      (add_nonneg (positiveGaussianMoment_nonneg _ _ _)
        (mul_nonneg (by norm_num) (positiveGaussianMoment_nonneg _ _ _)))
      (mul_nonneg (by positivity) (positiveGaussianMoment_nonneg _ _ _))
  have hG : D*(∑ k ∈ S, normalGauss b (X k)) ≤ 1/2+b*h^2/10+D/2 := by
    rcases hSign with hp | hn
    · have ha : S ⊆ T.filter (fun k => 0 ≤ X k) := fun k hk => Finset.mem_filter.2 ⟨hS hk,hp k hk⟩
      refine (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg ha (fun k _ _ => exp_nonneg _)) hD).trans ?_
      exact normalGauss_shifted_positive (n:=n) (a:=shift) hb hh
    · have ha : S ⊆ T.filter (fun k => X k ≤ 0) := fun k hk => Finset.mem_filter.2 ⟨hS hk,hn k hk⟩
      refine (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg ha (fun k _ _ => exp_nonneg _)) hD).trans ?_
      exact normalGauss_shifted_negative (n:=n) (a:=shift) hb hh
  have hc : D*(h*(∑ k ∈ S, c k)) ≤ (52/45)*h/sqrt b+(13/15)*h^2 := by
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hS (fun k _ _ => hcc k)) hh) hD)
    have H := normalCorrection_lattice (n:=n) (a:=shift) hb hh
    change sqrt b*(h*(∑ k ∈ T,c k))≤_ at H
    have K := mul_le_mul_of_nonneg_left H (show 0 ≤ h/sqrt (2*π) by positivity)
    have hm := mul_le_mul_of_nonneg_right normalizing_constant_le
      (show 0 ≤ h*((26/9:ℝ)/sqrt b+(13/6)*h) by positivity)
    dsimp only [T] at K
    unfold D
    ring_nf at K hm ⊢
    linarith only [K,hm]
  have hDD : D/2 ≤ sqrt b*h/5 := by
    have H := mul_le_mul_of_nonneg_right normalizing_constant_le (show 0 ≤ sqrt b*h by positivity)
    unfold D
    ring_nf at H ⊢
    linarith only [H]
  change D*(∑ k ∈ S, normalAllEnvelope b h (X k)) ≤ _
  have he : (∑ k ∈ S, normalAllEnvelope b h (X k)) =
      (∑ k ∈ S, normalGauss b (X k)) + h*(∑ k ∈ S,c k) := by
    unfold normalAllEnvelope
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  rw [he,mul_add]
  linarith only [hG,hc,hDD]

#print axioms normalHalfEnvelope_sum
end AgrawalIV1


namespace AgrawalIV1
open Real BinomialAngularKL
open scoped BigOperators

theorem binomial_tilt_signed_tail_le {n : ℕ} {p a L : ℝ} (hn : 0 < n)
    (hp : 0 < p) (hp1 : p < 1) (ha : 0 < a) (ha1 : a ≤ 1)
    (S : Finset ℕ) (hS : S ⊆ Finset.range (n+1))
    (hSign : (∀ k ∈ S, (n:ℝ)*p ≤ (k:ℝ)) ∨ (∀ k ∈ S, (k:ℝ) ≤ (n:ℝ)*p)) :
    (∑ k ∈ S.filter (fun k : ℕ => L ≤ (n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p),
      normalBinomialTerm n p a k) ≤ (1/a)*exp (-a*L) := by
  unfold normalBinomialTerm
  apply finite_tilt_tail_le (countMass n p)
    (fun k : ℕ => (n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p) S ha ha1 (by norm_num)
    (fun k => countMass_nonneg n k hp.le hp1.le)
  intro t _
  have hN : 0 < (n:ℝ) := by exact_mod_cast hn
  rcases hSign with hu | hl
  · have hsub : (S.filter (fun k : ℕ => t ≤ (n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)) ⊆
        (Finset.range (n+1)).filter (fun k : ℕ => p ≤ (k:ℝ)/(n:ℝ) ∧
          t ≤ (n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p) := by
      intro k hk
      obtain ⟨hk,ht⟩ := Finset.mem_filter.1 hk
      exact Finset.mem_filter.2 ⟨hS hk,(le_div_iff₀ hN).2 (by rw [mul_comm]; exact hu k hk),ht⟩
    simpa only [one_mul] using
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => countMass_nonneg n k hp.le hp1.le))
        |>.trans (binomial_upper_deviance_tail hp hp1)
  · have hsub : (S.filter (fun k : ℕ => t ≤ (n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)) ⊆
        (Finset.range (n+1)).filter (fun k : ℕ => (k:ℝ)/(n:ℝ) ≤ p ∧
          t ≤ (n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p) := by
      intro k hk
      obtain ⟨hk,ht⟩ := Finset.mem_filter.1 hk
      exact Finset.mem_filter.2 ⟨hS hk,(div_le_iff₀ hN).2 (by rw [mul_comm]; exact hl k hk),ht⟩
    simpa only [one_mul] using
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => countMass_nonneg n k hp.le hp1.le))
        |>.trans (binomial_lower_deviance_tail hn hp hp1)

#print axioms binomial_tilt_signed_tail_le
end AgrawalIV1


namespace AgrawalIV1
open BinomialAngularKL
open Real Set
open scoped BigOperators
theorem normal_binomial_signed_window_one {n : ℕ} {p b : ℝ} (hn : 0 < n)
    (hp : 0 < p) (hp' : p ≤ 1/2) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (T : Finset ℕ) (hT : T ⊆ Finset.range (n+1))
    (hSign : (∀ k ∈ T, (n:ℝ)*p ≤ (k:ℝ)) ∨ (∀ k ∈ T, (k:ℝ) ≤ (n:ℝ)*p)) :
    sqrt b*(∑ k ∈ T, normalBinomialTerm n p b k) ≤
      1/2 + b*(1/sqrt ((n:ℝ)*(p*(1-p))))^2/10 + sqrt b*(1/sqrt ((n:ℝ)*(p*(1-p))))/5 +
      (52/45)*(1/sqrt ((n:ℝ)*(p*(1-p))))/sqrt b + (13/15)*(1/sqrt ((n:ℝ)*(p*(1-p))))^2 +
      exp (-(b*(sqrt ((n:ℝ)*(p*(1-p))))^2/24))/sqrt b := by
  let N : ℝ := n
  let v := p*(1-p)
  let s := sqrt (N*v)
  let h := 1/s
  let shift := -N*p/s
  let C := sqrt (2*π)*s
  let I : ℕ → Prop := fun k => |(k:ℝ)/N-p| < v/3
  classical
  let S := Finset.range (n+1)
  let A := T.filter I
  let B := T.filter (fun k => ¬ I k)
  let f := normalBinomialTerm n p b
  let G := fun k : ℕ => normalAllEnvelope b h (shift+(k:ℝ)*h)
  have hN : 0 < N := by dsimp only [N]; exact_mod_cast hn
  have hp1 : p < 1 := by linarith
  have hv : 0 < v := mul_pos hp (sub_pos.mpr hp1)
  have hs : 0 < s := sqrt_pos.2 (mul_pos hN hv)
  have hss : s^2=N*v := sq_sqrt (by positivity)
  have hbs := sqrt_pos.2 hb0
  have hhh : 0 < h := by dsimp [h]; positivity
  have hπ : 0 < sqrt (2*π) := by positivity
  have hC : 0 < C := mul_pos hπ hs
  have hff (k : ℕ) : 0 ≤ f k := mul_nonneg
    (countMass_nonneg n k hp.le hp1.le) (exp_nonneg _)
  have hfG (k : ℕ) (hk : k ∈ A) : C*f k ≤ G k := by
    have hkS : k ∈ S := hT (Finset.mem_filter.1 hk).1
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
  have hnormal : sqrt b*(∑ k ∈ A, f k) ≤
      1/2+b*h^2/10+sqrt b*h/5+(52/45)*h/sqrt b+(13/15)*h^2 := by
    have hsumG : C*(∑ k ∈ A, f k) ≤ ∑ k ∈ A, G k := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk => hfG k hk
    have hL := mul_le_mul_of_nonneg_left hsumG
      (show 0 ≤ sqrt b*h/sqrt (2*π) by positivity)
    have hc : (sqrt b*h/sqrt (2*π))*C = sqrt b := by
      dsimp [C,h]
      field_simp [hπ.ne',hs.ne']
    rw [← mul_assoc,hc] at hL
    refine hL.trans (normalHalfEnvelope_sum hb0 hhh.le A ((Finset.filter_subset _ _).trans hT) ?_)
    have hx (k : ℕ) : shift+(k:ℝ)*h = ((k:ℝ)-N*p)/s := by dsimp [shift,h]; ring
    rcases hSign with ha | ha
    · exact Or.inl fun k hk => by
        rw [hx]
        exact div_nonneg (sub_nonneg.mpr (ha k (Finset.mem_filter.1 hk).1)) hs.le
    · exact Or.inr fun k hk => by
        rw [hx]
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ha k (Finset.mem_filter.1 hk).1)) hs.le
  have hB : ∑ k ∈ B, f k ≤ (1/b)*exp (-b*(s^2/24)) := by
    have hsubset : B ⊆ T.filter (fun k => s^2/24 ≤ N*bernKL ((k:ℝ)/N) p) := by
      intro k hk
      have hkS := hT (Finset.mem_filter.1 hk).1
      have hnot : ¬ |(k:ℝ)/N-p| < v/3 := (Finset.mem_filter.1 hk).2
      have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hkS)
      have hreal : (k:ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hkn
      have h0 : 0 ≤ (k:ℝ)/N := by positivity
      have h1 : (k:ℝ)/N ≤ 1 := (div_le_one hN).2 hreal
      have hkl := normalKL_outside_window hp hp' h0 h1 (le_of_not_gt hnot)
      refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hk).1,?_⟩
      rw [hss,show N*v/24=N*(v/24) by ring]
      exact mul_le_mul_of_nonneg_left hkl hN.le
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun k _ _ => hff k)).trans
      (binomial_tilt_signed_tail_le (L:=s^2/24) hn hp hp1 hb0 hb1 T hT hSign)
  have htail : sqrt b*(∑ k ∈ B, f k) ≤ exp (-(b*s^2/24))/sqrt b := by
    have H := mul_le_mul_of_nonneg_left hB hbs.le
    refine H.trans_eq ?_
    have hbS := sq_sqrt hb0.le
    generalize sqrt b = z at H hbS hbs ⊢
    rw [show -b*(s^2/24)=-(b*s^2/24) by ring]
    have hcz : z*(1/b)=1/z := by rw [← hbS]; field_simp [hbs.ne']
    rw [← mul_assoc,hcz]
    ring
  have hsplit : (∑ k ∈ A, f k)+(∑ k ∈ B, f k) = ∑ k ∈ T, f k :=
    Finset.sum_filter_add_sum_filter_not T I f
  have H := add_le_add hnormal htail
  rw [← mul_add,hsplit] at H
  exact H

#print axioms normal_binomial_signed_window_one
end AgrawalIV1


namespace AgrawalIV1
open Real

noncomputable def signedNormalErrorOne (s b : ℝ) : ℝ :=
  b*(1/s)^2/10+sqrt b*(1/s)/5+(52/45)*(1/s)/sqrt b+
    (13/15)*(1/s)^2+exp (-(b*s^2/24))/sqrt b

private theorem expNeg_le_pow64 (z : ℝ) (hz : 0 ≤ z) :
    exp (-z) ≤ 1 / (1+z/64)^64 := by
  have hbase : 0 < 1+z/64 := by linarith
  have hp : (1+z/64)^64 ≤ (exp (z/64))^64 :=
    pow_le_pow_left₀ hbase.le (by linarith [Real.add_one_le_exp (z/64)]) _
  have he : (exp (z/64))^64 = exp z := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he] at hp
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (pow_pos hbase _) hp

noncomputable def signedBox128 (l u : ℝ) : ℝ :=
  u^2*(1/128)^2/10+u*(1/128)/5+(52/45)*(1/128)/l+
    (13/15)*(1/128)^2+(1/(1+(l^2*128^2/24)/64)^64)/l

theorem signedNormalErrorOne_box {s b l u : ℝ} (hs : 128 ≤ s) (hl : 0 < l)
    (hlt : l ≤ sqrt b) (htu : sqrt b ≤ u) :
    signedNormalErrorOne s b ≤ signedBox128 l u := by
  have ht := hl.trans_le hlt
  have hb : 0 ≤ b := by
    by_contra! h
    rw [sqrt_eq_zero_of_nonpos h.le] at ht
    exact lt_irrefl 0 ht
  have h0 : 0 < s := by linarith
  have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<128) hs
  have hpos : 0 ≤ 1/s := by positivity
  have h2 := pow_le_pow_left₀ hpos h 2
  have hss : (128:ℝ)^2 ≤ s^2 := pow_le_pow_left₀ (by norm_num) hs 2
  have hbu : b ≤ u^2 := by
    rw [← sq_sqrt hb]
    exact pow_le_pow_left₀ ht.le htu 2
  have hbl : l^2 ≤ b := by
    rw [← sq_sqrt hb]
    exact pow_le_pow_left₀ hl.le hlt 2
  have hY : l^2*128^2/24 ≤ b*s^2/24 :=
    div_le_div_of_nonneg_right (mul_le_mul hbl hss (by positivity) hb) (by norm_num)
  have he := (Real.exp_le_exp.mpr (neg_le_neg hY)).trans (expNeg_le_pow64 _ (by positivity))
  have hT : 1/sqrt b ≤ 1/l := one_div_le_one_div_of_le hl hlt
  have hu : 0 ≤ u := ht.le.trans htu
  have aa := div_le_div_of_nonneg_right (mul_le_mul hbu h2 (by positivity) (by positivity)) (by norm_num : (0:ℝ)≤10)
  have cc := div_le_div_of_nonneg_right (mul_le_mul htu h hpos hu) (by norm_num : (0:ℝ)≤5)
  have dd := mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤52/45))
    hT (by positivity) (by positivity)
  have ee := mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ)≤13/15)
  have ff := mul_le_mul he hT (by positivity) (by positivity)
  unfold signedNormalErrorOne signedBox128
  simp only [div_eq_mul_inv,one_mul] at aa cc dd ee ff ⊢
  exact add_le_add (add_le_add (add_le_add (add_le_add aa cc) dd) ee) ff

private theorem signedGap_box {s b l u : ℝ}
    (hs : 128 ≤ s) (hl : 0 < l) (hla : l ≤ sqrt b) (hau : sqrt b ≤ u)
    (hc : (1+u)/2+signedBox128 l u+u*signedBox128 1 1 ≤ 1) :
    (1+sqrt b)/2+signedNormalErrorOne s b+sqrt b*signedNormalErrorOne s 1 ≤ 1 := by
  have h1 := signedNormalErrorOne_box (b:=1) (l:=1) (u:=1) hs (by norm_num) (by norm_num) (by norm_num)
  have hB := signedNormalErrorOne_box hs hl hla hau
  have hB1 : 0 ≤ signedBox128 1 1 := by unfold signedBox128; positivity
  have hM := mul_le_mul hau h1 (by unfold signedNormalErrorOne; positivity) ((sqrt_nonneg b).trans hau)
  linarith only [hc,hB,hM,hau]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem signedGap128 {s b : ℝ} (hs : 128 ≤ s) (ha : 1/169 ≤ b) (hb : b ≤ 7/8) :
    (1+sqrt b)/2+signedNormalErrorOne s b+sqrt b*signedNormalErrorOne s 1 ≤ 1 := by
  have hL : (1:ℝ)/13 ≤ sqrt b := (Real.le_sqrt (by norm_num) (by linarith)).2 (by linarith)
  have hU : sqrt b ≤ 15/16 := (Real.sqrt_le_left (by norm_num)).2 (by linarith)
  by_cases h0 : sqrt b ≤ 1/10
  · apply signedGap_box (l:=1/13) (u:=1/10) hs (by norm_num) (by linarith) h0
    norm_num [signedBox128]
  by_cases h1 : sqrt b ≤ 1/8
  · apply signedGap_box (l:=1/10) (u:=1/8) hs (by norm_num) (by linarith) h1
    norm_num [signedBox128]
  by_cases h2 : sqrt b ≤ 1/4
  · apply signedGap_box (l:=1/8) (u:=1/4) hs (by norm_num) (by linarith) h2
    norm_num [signedBox128]
  by_cases h3 : sqrt b ≤ 1/2
  · apply signedGap_box (l:=1/4) (u:=1/2) hs (by norm_num) (by linarith) h3
    norm_num [signedBox128]
  by_cases h4 : sqrt b ≤ 3/4
  · apply signedGap_box (l:=1/2) (u:=3/4) hs (by norm_num) (by linarith) h4
    norm_num [signedBox128]
  by_cases h5 : sqrt b ≤ 7/8
  · apply signedGap_box (l:=3/4) (u:=7/8) hs (by norm_num) (by linarith) h5
    norm_num [signedBox128]
  apply signedGap_box (l:=7/8) (u:=15/16) hs (by norm_num) (by linarith) hU
  norm_num [signedBox128]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem signedAnchor128 {s : ℝ} (hs : 128 ≤ s) :
    (1+sqrt (7/8))/2+signedNormalErrorOne s (7/8)+sqrt (7/8)*signedNormalErrorOne s 1
      ≤ sqrt (7/8)*(17/16) := by
  have hL : (93:ℝ)/100 ≤ sqrt (7/8) := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hU : sqrt ((7:ℝ)/8) ≤ 15/16 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have h1 := signedNormalErrorOne_box (b:=1) (l:=1) (u:=1) hs (by norm_num) (by norm_num) (by norm_num)
  have hB := signedNormalErrorOne_box hs (by norm_num) hL hU
  have hB1 : 0 ≤ signedBox128 1 1 := by unfold signedBox128; positivity
  have hM := mul_le_mul hU h1 (by unfold signedNormalErrorOne; positivity) (by norm_num : (0:ℝ)≤15/16)
  have hc : 1/2+signedBox128 (93/100) (15/16)+(15/16)*signedBox128 1 1 ≤ (9:ℝ)/16*(93/100) := by
    norm_num [signedBox128]
  linarith only [hB,hM,hc,hL]

#print axioms signedGap128
#print axioms signedAnchor128
end AgrawalIV1


namespace AgrawalIV1
open BinomialAngularKL
open Real
open scoped BigOperators

noncomputable def signedMoment (n : ℕ) (p a : ℝ) (P : ℕ → Prop) : ℝ := by
  classical
  exact ∑ k ∈ Finset.range (n+1), if P k then normalBinomialTerm n p a k else countMass n p k

theorem signedMoment_normalized {n : ℕ} {p a : ℝ} (hn : 0 < n)
    (hp : 0 < p) (hp' : p ≤ 1/2) (ha : 0 < a) (ha1 : a ≤ 1)
    (P : ℕ → Prop)
    (hSign : ((∀ k, P k → (n:ℝ)*p ≤ (k:ℝ)) ∧ (∀ k, ¬P k → (k:ℝ) ≤ (n:ℝ)*p)) ∨
      ((∀ k, P k → (k:ℝ) ≤ (n:ℝ)*p) ∧ (∀ k, ¬P k → (n:ℝ)*p ≤ (k:ℝ)))) :
    sqrt a*signedMoment n p a P ≤
      (1+sqrt a)/2+signedNormalErrorOne (sqrt ((n:ℝ)*(p*(1-p)))) a+
          sqrt a*signedNormalErrorOne (sqrt ((n:ℝ)*(p*(1-p)))) 1 := by
  classical
  let R := Finset.range (n+1)
  let A := R.filter P
  let B := R.filter (fun k => ¬ P k)
  let s := sqrt ((n:ℝ)*(p*(1-p)))
  have hA : (∀ k ∈ A, (n:ℝ)*p ≤ (k:ℝ)) ∨ (∀ k ∈ A, (k:ℝ) ≤ (n:ℝ)*p) := by
    rcases hSign with h | h
    · exact Or.inl fun k hk => h.1 k (Finset.mem_filter.1 hk).2
    · exact Or.inr fun k hk => h.1 k (Finset.mem_filter.1 hk).2
  have hB : (∀ k ∈ B, (n:ℝ)*p ≤ (k:ℝ)) ∨ (∀ k ∈ B, (k:ℝ) ≤ (n:ℝ)*p) := by
    rcases hSign with h | h
    · exact Or.inr fun k hk => h.2 k (Finset.mem_filter.1 hk).2
    · exact Or.inl fun k hk => h.2 k (Finset.mem_filter.1 hk).2
  have haA : sqrt a*(∑ k ∈ A, normalBinomialTerm n p a k) ≤ 1/2+signedNormalErrorOne s a := by
    have H := normal_binomial_signed_window_one hn hp hp' ha ha1 A (Finset.filter_subset _ _) hA
    unfold signedNormalErrorOne s
    linarith only [H]
  have hbB : (∑ k ∈ B, countMass n p k) ≤ 1/2+signedNormalErrorOne s 1 := by
    have H := normal_binomial_signed_window_one hn hp hp' (by norm_num : (0:ℝ)<1) le_rfl B (Finset.filter_subset _ _) hB
    simp only [Real.sqrt_one,one_mul,normalBinomialTerm,sub_self,zero_mul,Real.exp_zero,mul_one] at H
    unfold signedNormalErrorOne s
    simp only [Real.sqrt_one,one_mul,div_one]
    linarith only [H]
  have hsum : signedMoment n p a P =
      (∑ k ∈ A, normalBinomialTerm n p a k)+(∑ k ∈ B,countMass n p k) := by
    unfold signedMoment
    rw [← Finset.sum_filter_add_sum_filter_not R P
      (fun k => if P k then normalBinomialTerm n p a k else countMass n p k)]
    congr 1
    · exact Finset.sum_congr rfl fun k hk => if_pos (Finset.mem_filter.1 hk).2
    · exact Finset.sum_congr rfl fun k hk => if_neg (Finset.mem_filter.1 hk).2
  rw [hsum,mul_add]
  have H := add_le_add haA (mul_le_mul_of_nonneg_left hbB (sqrt_nonneg a))
  linarith only [H]

theorem signedMoment_middle_normal {n : ℕ} {p a : ℝ} (hn : 0 < n)
    (hp : 0 < p) (hp' : p ≤ 1/2) (ha : 1/169 ≤ a) (ha' : a ≤ 7/8)
    (hs : 128 ≤ sqrt ((n:ℝ)*(p*(1-p))))
    (P : ℕ → Prop)
    (hSign : ((∀ k, P k → (n:ℝ)*p ≤ (k:ℝ)) ∧ (∀ k, ¬P k → (k:ℝ) ≤ (n:ℝ)*p)) ∨
      ((∀ k, P k → (k:ℝ) ≤ (n:ℝ)*p) ∧ (∀ k, ¬P k → (n:ℝ)*p ≤ (k:ℝ)))) :
    signedMoment n p a P ≤ 1/sqrt a := by
  have has : 0 < sqrt a := sqrt_pos.2 (by linarith)
  have hg := signedMoment_normalized (a:=a) hn hp hp' (by linarith) (by linarith) P hSign
  have h := hg.trans (signedGap128 hs ha ha')
  exact (le_div_iff₀ has).2 (by simpa only [mul_comm] using h)

theorem signedMoment_anchor_normal {n : ℕ} {p : ℝ} (hn : 0 < n)
    (hp : 0 < p) (hp' : p ≤ 1/2) (hs : 128 ≤ sqrt ((n:ℝ)*(p*(1-p))))
    (P : ℕ → Prop)
    (hSign : ((∀ k, P k → (n:ℝ)*p ≤ (k:ℝ)) ∧ (∀ k, ¬P k → (k:ℝ) ≤ (n:ℝ)*p)) ∨
      ((∀ k, P k → (k:ℝ) ≤ (n:ℝ)*p) ∧ (∀ k, ¬P k → (n:ℝ)*p ≤ (k:ℝ)))) :
    signedMoment n p (7/8) P ≤ 17/16 := by
  have hg := signedMoment_normalized (a:=7/8) hn hp hp' (by norm_num) (by norm_num) P hSign
  have h := hg.trans (signedAnchor128 hs)
  exact le_of_mul_le_mul_left h (by positivity)

#print axioms signedMoment_normalized
#print axioms signedMoment_middle_normal
#print axioms signedMoment_anchor_normal
end AgrawalIV1


namespace AgrawalIV1
open Real Set
open scoped BigOperators

theorem half_exponent_target_le {x : ℝ} (_hx : 0 ≤ x) (hx1 : x < 1) :
    1+x/2 ≤ 1/sqrt (1-x) := by
  have hp : 0 < sqrt (1-x) := sqrt_pos.2 (by linarith)
  have hi := sq_sqrt (show 0 ≤ 1-x by linarith)
  apply (le_div_iff₀ hp).2
  have hf := mul_nonneg (sq_nonneg (sqrt (1-x)-1)) (show 0 ≤ sqrt (1-x)+2 by positivity)
  nlinarith only [hf,hi,congrArg (fun y : ℝ => sqrt (1-x)*y) hi]
  
theorem one_sided_small_tilt_of_anchor {ι : Type*} (S : Finset ι) {w Y : ι → ℝ} {x : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1/8) (hw : ∀ k ∈ S, 0 ≤ w k)
    (hmass : ∑ k ∈ S, w k = 1)
    (hanchor : ∑ k ∈ S, w k*exp (Y k/8) ≤ 17/16) :
    (∑ k ∈ S, w k*exp (x*Y k)) ≤ 1/sqrt (1-x) := by
  let a : ℝ := 1-8*x
  let b : ℝ := 8*x
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hab : a+b=1 := by dsimp [a,b]; ring
  have hpt (k : ι) (hk : k ∈ S) :
      w k*exp (x*Y k) ≤ a*w k+b*(w k*exp (Y k/8)) := by
    have h := convexOn_exp.2 (show (0:ℝ) ∈ (Set.univ : Set ℝ) by trivial)
      (show Y k/8 ∈ (Set.univ : Set ℝ) by trivial) ha hb hab
    change exp (a*0+b*(Y k/8)) ≤ a*exp 0+b*exp (Y k/8) at h
    rw [show a*0+b*(Y k/8)=x*Y k by dsimp [b]; ring,exp_zero,mul_one] at h
    have H := mul_le_mul_of_nonneg_left h (hw k hk)
    convert H using 1
    ring
  have h := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hmass,mul_one] at h
  have hB := mul_le_mul_of_nonneg_left hanchor hb
  refine le_trans ?_ (half_exponent_target_le hx (by linarith))
  dsimp [a,b] at h hB
  linarith only [h,hB]

#print axioms one_sided_small_tilt_of_anchor
end AgrawalIV1


namespace AgrawalIV1
open Real BinomialAngularKL
open scoped BigOperators

noncomputable def signedHighMoment (n : ℕ) (p x : ℝ) : ℝ :=
  signedMoment n p (1-x) (fun k => (n:ℝ)*p < (k:ℝ))

private theorem signedHighMoment_reflect {n : ℕ} (hn : 0 < n) (p x : ℝ) :
    signedHighMoment n p x =
      signedMoment n (1-p) (1-x) (fun k => (k:ℝ) < (n:ℝ)*(1-p)) := by
  classical
  unfold signedHighMoment signedMoment
  rw [← Finset.sum_range_reflect
    (fun k => if (k:ℝ) < (n:ℝ)*(1-p) then normalBinomialTerm n (1-p) (1-x) k
      else countMass n (1-p) k)]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
  rw [Nat.add_sub_cancel]
  have hc := countMass_reflect hkn p
  have hi : ((n-k:ℕ):ℝ) < (n:ℝ)*(1-p) ↔ (n:ℝ)*p < (k:ℝ) := by
    rw [Nat.cast_sub hkn]
    constructor <;> intro h <;> linarith
  have H : normalBinomialTerm n (1-p) (1-x) (n-k) = normalBinomialTerm n p (1-x) k := by
    unfold normalBinomialTerm
    rw [reflect_frequency hn hkn,bernKL_reflect,hc]
  by_cases h : (n:ℝ)*p < (k:ℝ)
  · simp [h,hi.mpr h,H]
  · have h' : ¬ ((n-k:ℕ):ℝ) < (n:ℝ)*(1-p) := fun hh => h (hi.mp hh)
    simp [h,h',hc]

theorem agrawal_IV2_normal_middle {n : ℕ} {p x : ℝ} (hn : 0 < n)
    (hp : 0 < p) (hp1 : p < 1) (hx : 1/8 ≤ x) (hx' : x ≤ 168/169)
    (hs : 128 ≤ sqrt ((n:ℝ)*(p*(1-p)))) :
    signedHighMoment n p x ≤ 1/sqrt (1-x) := by
  have ha : ((1:ℝ)/169) ≤ 1-x := by linarith
  have ha' : 1-x ≤ (7:ℝ)/8 := by linarith
  by_cases hp' : p ≤ 1/2
  · exact signedMoment_middle_normal hn hp hp' ha ha' hs _
      (Or.inl ⟨fun _ h => h.le,fun _ h => le_of_not_gt h⟩)
  · rw [signedHighMoment_reflect hn]
    have hs' : 128 ≤ sqrt ((n:ℝ)*((1-p)*(1-(1-p)))) := by
      rw [show 1-(1-p)=p by ring, mul_comm (1-p) p]
      exact hs
    exact signedMoment_middle_normal hn (by linarith) (by linarith) ha ha' hs' _
      (Or.inr ⟨fun _ h => h.le,fun _ h => le_of_not_gt h⟩)

theorem agrawal_IV2_normal_anchor {n : ℕ} {p : ℝ} (hn : 0 < n)
    (hp : 0 < p) (hp1 : p < 1)
    (hs : 128 ≤ sqrt ((n:ℝ)*(p*(1-p)))) :
    signedHighMoment n p (1/8) ≤ 17/16 := by
  by_cases hp' : p ≤ 1/2
  · unfold signedHighMoment
    rw [show (1:ℝ)-1/8=7/8 by norm_num]
    exact signedMoment_anchor_normal hn hp hp' hs _
      (Or.inl ⟨fun _ h => h.le,fun _ h => le_of_not_gt h⟩)
  · rw [signedHighMoment_reflect hn,show (1:ℝ)-1/8=7/8 by norm_num]
    have hs' : 128 ≤ sqrt ((n:ℝ)*((1-p)*(1-(1-p)))) := by
      rw [show 1-(1-p)=p by ring, mul_comm (1-p) p]
      exact hs
    exact signedMoment_anchor_normal hn (by linarith) (by linarith) hs' _
      (Or.inr ⟨fun _ h => h.le,fun _ h => le_of_not_gt h⟩)

private theorem signedHighMoment_eq_sum (n : ℕ) (p x : ℝ) :
    signedHighMoment n p x =
      ∑ k ∈ Finset.range (n+1), countMass n p k *
        exp (x*(if (n:ℝ)*p < (k:ℝ) then (n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p else 0)) := by
  unfold signedHighMoment signedMoment
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : (n:ℝ)*p < (k:ℝ)
  · simp only [h,if_true,normalBinomialTerm,sub_sub_cancel]
  · simp only [h,if_false,mul_zero,exp_zero,mul_one]

theorem agrawal_IV2_normal_through_168_169 {n : ℕ} {p x : ℝ} (hn : 0 < n)
    (hp : 0 < p) (hp1 : p < 1) (hx : 0 ≤ x) (hx' : x ≤ 168/169)
    (hs : 128 ≤ sqrt ((n:ℝ)*(p*(1-p)))) :
    signedHighMoment n p x ≤ 1/sqrt (1-x) := by
  by_cases h : 1/8 ≤ x
  · exact agrawal_IV2_normal_middle hn hp hp1 h hx' hs
  have hA := agrawal_IV2_normal_anchor hn hp hp1 hs
  rw [signedHighMoment_eq_sum] at hA ⊢
  apply one_sided_small_tilt_of_anchor _ hx (le_of_not_ge h)
    (fun k _ => countMass_nonneg n k hp.le hp1.le) (countMass_sum n p)
  have he (v : ℝ) : (1/8:ℝ)*v = v/8 := by ring
  simpa only [he] using hA

#print axioms agrawal_IV2_normal_middle
#print axioms agrawal_IV2_normal_anchor
#print axioms agrawal_IV2_normal_through_168_169
end AgrawalIV1


namespace AgrawalIV1
open Real Filter Set
open scoped Topology

theorem countKL_fit_log {N k q : ℝ} (hq : 0<q) (hN : q<N) :
    countKL N k q = k*log k+(N-k)*log (N-k)-k*log q-(N-k)*log (N-q) := by
  have h (z t : ℝ) (ht : t≠0) : z*log (z/t)=z*log z-z*log t := by
    by_cases hz : z=0
    · simp [hz]
    · rw [log_div hz ht]
      ring
  unfold countKL poissonDev
  rw [h _ _ hq.ne',h _ _ (sub_pos.mpr hN).ne']
  ring

theorem countKL_hasDerivAt_fit {N k q : ℝ} (hq : 0<q) (hN : q<N) :
    HasDerivAt (countKL N k) (-k/q+(N-k)/(N-q)) q := by
  have h₀ := Real.hasDerivAt_log hq.ne'
  have h₁ := ((hasDerivAt_id q).const_sub N).log (sub_pos.mpr hN).ne'
  have hD := (((h₀.const_mul k).const_sub (k*log k+(N-k)*log (N-k))).sub
      (h₁.const_mul (N-k)))
  have hv : -(k*q⁻¹) - (N-k)*(-1/(N-q)) = -k/q+(N-k)/(N-q) := by
    field_simp [hq.ne',(sub_pos.mpr hN).ne']
    ring
  simp only [id_eq] at hD
  rw [hv] at hD
  apply hD.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hq hN] with x hx
  exact countKL_fit_log hx.1 hx.2

theorem countKL_fit_deriv2 {N k q : ℝ} (hq : 0<q) (hN : q<N) :
    HasDerivAt (fun x : ℝ => -k/x+(N-k)/(N-x)) (k/q^2+(N-k)/(N-q)^2) q := by
  have hd₀ := (hasDerivAt_const q (-k)).div (hasDerivAt_id q) hq.ne'
  have hd₁ := (hasDerivAt_const q (N-k)).div ((hasDerivAt_id q).const_sub N) (sub_pos.mpr hN).ne'
  convert hd₀.add hd₁ using 1
  · funext x; rfl
  · simp

#print axioms countKL_hasDerivAt_fit
#print axioms countKL_fit_deriv2
end AgrawalIV1


namespace AgrawalIV1
open Real Filter Set
open scoped Topology BigOperators

noncomputable def fitSlope (N k q : ℝ) : ℝ := -k/q+(N-k)/(N-q)
noncomputable def fitAccel (N k q : ℝ) : ℝ := k/q^2+(N-k)/(N-q)^2
noncomputable def tiltFitTerm (N k m a q : ℝ) : ℝ := m*exp (-a*countKL N k q)

theorem tiltFitTerm_hasDerivAt {N k m a q : ℝ} (hq : 0<q) (hN : q<N) :
    HasDerivAt (tiltFitTerm N k m a) (-a*fitSlope N k q*tiltFitTerm N k m a q) q := by
  have H := (((countKL_hasDerivAt_fit (k:=k) hq hN).const_mul (-a)).exp.const_mul m)
  convert H using 1
  · rfl
  · unfold fitSlope tiltFitTerm
    ring

theorem tiltFitTerm_slope_hasDerivAt {N k m a q : ℝ} (hq : 0<q) (hN : q<N) :
    HasDerivAt (fun t => -a*fitSlope N k t*tiltFitTerm N k m a t)
      ((a^2*(fitSlope N k q)^2-a*fitAccel N k q)*tiltFitTerm N k m a q) q := by
  have H : HasDerivAt (fitSlope N k) (fitAccel N k q) q := countKL_fit_deriv2 hq hN
  have J := (H.const_mul (-a)).mul (tiltFitTerm_hasDerivAt (k:=k) (m:=m) (a:=a) hq hN)
  convert J using 1
  ring

theorem curvature_implies_convex {A B l u C : ℝ} {f f₁ f₂ : ℝ → ℝ}
    (hA : A<l) (hB : u<B)
    (h₁ : ∀ q ∈ Ioo A B, HasDerivAt f (f₁ q) q)
    (h₂ : ∀ q ∈ Ioo A B, HasDerivAt f₁ (f₂ q) q)
    (hC : ∀ q ∈ Icc l u, -C≤f₂ q) :
    ConvexOn ℝ (Icc l u) (fun q => f q+C*q^2/2) := by
  let g := fun q => f q+C*q^2/2
  have hE : ∀ q ∈ Icc l u, q ∈ Ioo A B := by
    intro q h
    exact ⟨hA.trans_le h.1,h.2.trans_lt hB⟩
  have hg₁ (q : ℝ) (hq : q ∈ Ioo A B) :
      HasDerivAt g (f₁ q+C*q) q := by
    have J := (h₁ q hq).add (((hasDerivAt_id q).pow 2).const_mul (C/2))
    convert J using 1
    · funext t
      dsimp [g]
      ring
    · simp
      ring
  have hg₂ (q : ℝ) (hq : q ∈ Ioo A B) :
      HasDerivAt (deriv g) (f₂ q+C) q := by
    have J := (h₂ q hq).add ((hasDerivAt_id q).const_mul C)
    have K : HasDerivAt (fun t => f₁ t+C*t) (f₂ q+C) q := by
      convert J using 1
      · funext t; rfl
      · simp
    apply K.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hq.1 hq.2] with t ht
    exact (hg₁ t ht).deriv
  apply convexOn_of_deriv2_nonneg' (convex_Icc l u)
  · intro q hq
    exact (hg₁ q (hE q hq)).differentiableAt.differentiableWithinAt
  · intro q hq
    exact (hg₂ q (hE q hq)).differentiableAt.differentiableWithinAt
  · intro q hq
    change 0 ≤ deriv (deriv g) q
    rw [(hg₂ q (hE q hq)).deriv]
    linarith [hC q hq]

#print axioms tiltFitTerm_slope_hasDerivAt
#print axioms curvature_implies_convex
end AgrawalIV1


namespace AgrawalIV1
open Real

/-- A uniform lower bound on curvature controls both sides of each chord.
The two endpoint values need not have any particular sign. -/
theorem curvature_chord_bound {l u x C B : ℝ} {f : ℝ → ℝ}
    (hlu : l<u) (hxL : l≤x) (hxU : x≤u) (hC : 0≤C)
    (hconv : ConvexOn ℝ (Set.Icc l u) (fun y => f y+C*y^2/2))
    (hfl : f l≤B) (hfu : f u≤B) :
    f x ≤ B+C*(u-l)^2/8 := by
  let a : ℝ := (u-x)/(u-l)
  let b : ℝ := (x-l)/(u-l)
  have hd : 0<u-l := sub_pos.2 hlu
  have ha : 0≤a := div_nonneg (sub_nonneg.2 hxU) hd.le
  have hb : 0≤b := div_nonneg (sub_nonneg.2 hxL) hd.le
  have hs : a+b=1 := by dsimp [a,b]; field_simp [hd.ne']; ring
  have hx : a*l+b*u=x := by dsimp [a,b]; field_simp [hd.ne']; ring
  have hm := hconv.2 (Set.left_mem_Icc.mpr hlu.le) (Set.right_mem_Icc.mpr hlu.le) ha hb hs
  simp only [smul_eq_mul,hx] at hm
  have hB : a*f l+b*f u≤B := by
    have := add_le_add (mul_le_mul_of_nonneg_left hfl ha) (mul_le_mul_of_nonneg_left hfu hb)
    rwa [←add_mul,hs,one_mul] at this
  have hv : a*l^2+b*u^2-x^2=(x-l)*(u-x) := by
    dsimp [a,b]
    field_simp [hd.ne']
    ring
  have hk : (x-l)*(u-x)≤(u-l)^2/4 := by nlinarith [sq_nonneg (2*x-l-u)]
  have hfin := mul_le_mul_of_nonneg_left (hv.symm ▸ hk) (show 0≤C/2 by positivity)
  linarith

#print axioms curvature_chord_bound

end AgrawalIV1


namespace AgrawalIV1
open Real Set
open scoped BigOperators

private theorem fitAccel_bound {N k q l : ℝ} (hN : 0<N) (hk : 0≤k) (hkn : k≤N)
    (hl : 0<l) (hlq : l≤q) (hq : q≤N/2) :
    fitAccel N k q ≤ k/l^2+4/N := by
  have hD : 0<N-q := by linarith
  have hN2 : 0<N/2 := by positivity
  have h₀ : k/q^2 ≤ k/l^2 :=
    div_le_div_of_nonneg_left hk (pow_pos hl _) (pow_le_pow_left₀ hl.le hlq _)
  have h₁ : (N-k)/(N-q)^2 ≤ N/(N/2)^2 := by
    refine (div_le_div_of_nonneg_right (show N-k ≤ N by linarith) (sq_nonneg (N-q))).trans ?_
    exact div_le_div_of_nonneg_left hN.le (pow_pos hN2 _) (pow_le_pow_left₀ hN2.le (by linarith) _)
  have hE : N/(N/2)^2=4/N := by field_simp [hN.ne'] <;> norm_num
  rw [hE] at h₁
  exact add_le_add h₀ h₁

theorem finite_curvature_chord {N l u q a U₀ U₁ T : ℝ} (S : Finset ℕ) (m : ℕ → ℝ)
    (hN : 0<N) (hll : 0<l) (hlu : l<u) (hu : u≤N/2) (hlq : l≤q) (hqu : q≤u)
    (ha : 0≤a) (hU₀ : 0≤U₀) (hU₁ : 0≤U₁)
    (hkn : ∀ k ∈ S, (k:ℝ)≤N) (hm : ∀ k ∈ S, 0 ≤ m k)
    (hM₀ : ∀ x ∈ Icc l u, (∑ k ∈ S, tiltFitTerm N k (m k) a x)≤U₀)
    (hM₁ : ∀ x ∈ Icc l u, (∑ k ∈ S, (k:ℝ)*tiltFitTerm N k (m k) a x)≤U₁)
    (hL : (∑ k ∈ S, tiltFitTerm N k (m k) a l)≤T)
    (hR : (∑ k ∈ S, tiltFitTerm N k (m k) a u)≤T) :
    (∑ k ∈ S, tiltFitTerm N k (m k) a q) ≤
      T+a*(U₁/l^2+4*U₀/N)*(u-l)^2/8 := by
  let F := fun x => ∑ k ∈ S, tiltFitTerm N k (m k) a x
  let F₁ := fun x => ∑ k ∈ S, (-a)*fitSlope N k x*tiltFitTerm N k (m k) a x
  let F₂ := fun x => ∑ k ∈ S, (a^2*(fitSlope N k x)^2-a*fitAccel N k x)*tiltFitTerm N k (m k) a x
  let C := a*(U₁/l^2+4*U₀/N)
  have hC : 0≤C := by dsimp [C]; positivity
  have huN : u<N := by linarith

  have d₁ (x : ℝ) (hx : x ∈ Ioo (0:ℝ) N) : HasDerivAt F (F₁ x) x := by
    have J := HasDerivAt.sum (u:=S) (fun k _ => tiltFitTerm_hasDerivAt (k:=(k:ℝ)) (m:=m k) (a:=a) hx.1 hx.2)
    have he : (∑ k ∈ S, tiltFitTerm N (k:ℝ) (m k) a) = F := by
      funext t
      simp [F,Finset.sum_apply]
    rwa [he] at J
  have d₂ (x : ℝ) (hx : x ∈ Ioo (0:ℝ) N) : HasDerivAt F₁ (F₂ x) x := by
    have J := HasDerivAt.sum (u:=S) (fun k _ => tiltFitTerm_slope_hasDerivAt (k:=(k:ℝ)) (m:=m k) (a:=a) hx.1 hx.2)
    have he : (∑ k ∈ S, (fun t => -a*fitSlope N (k:ℝ) t*tiltFitTerm N (k:ℝ) (m k) a t)) = F₁ := by
      funext t
      simp [F₁,Finset.sum_apply]
    rwa [he] at J
  have hc (x : ℝ) (hx : x ∈ Icc l u) : -C≤F₂ x := by
    let G (k : ℕ) := tiltFitTerm N k (m k) a x
    have hG k (hk : k∈S) : 0≤G k := mul_nonneg (hm k hk) (exp_nonneg _)
    have huX : x≤N/2 := hx.2.trans hu
    have hpt : (∑ k ∈ S, (-a)*((k:ℝ)/l^2+4/N)*G k)≤F₂ x := by
      apply Finset.sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_right _ (hG k hk)
      have hD := fitAccel_bound hN (Nat.cast_nonneg k) (hkn k hk) hll hx.1 huX
      have haD := mul_le_mul_of_nonneg_left hD ha
      have hs : 0≤a^2*(fitSlope N k x)^2 := by positivity
      linarith only [haD,hs]
    refine le_trans ?_ hpt
    have hscale₁ := div_le_div_of_nonneg_right (hM₁ x hx) (sq_nonneg l)
    have hscale₀ := mul_le_mul_of_nonneg_left (hM₀ x hx) (show 0≤4/N by positivity)
    have hsum : (∑ k ∈ S, ((k:ℝ)/l^2+4/N)*G k) ≤ U₁/l^2+4*U₀/N := by
      calc
        _ = (∑ k ∈ S, (k:ℝ)*G k)/l^2+(4/N)*(∑ k ∈ S, G k) := by
          rw [Finset.sum_div,Finset.mul_sum,← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro k hk
          ring
        _ ≤ U₁/l^2+(4/N)*U₀ := add_le_add hscale₁ hscale₀
        _ = _ := by ring
    have HH := mul_le_mul_of_nonpos_left hsum (neg_nonpos.mpr ha)
    rw [Finset.mul_sum] at HH
    unfold C
    convert HH using 1
    · ring
    · apply Finset.sum_congr rfl
      intro k hk
      ring
  exact curvature_chord_bound hlu hlq hqu hC
    (curvature_implies_convex hll huN d₁ d₂ hc) hL hR

#print axioms finite_curvature_chord
end AgrawalIV1


namespace AgrawalIV1
open Real Set
open scoped BigOperators
theorem finite_signed_curvature_chord {N l u q a U₀ U₁ V T : ℝ} (S : Finset ℕ) (m : ℕ → ℝ)
    (hN : 0<N) (hll : 0<l) (hlu : l<u) (hu : u≤N/2) (hlq : l≤q) (hqu : q≤u)
    (ha : 0≤a) (hU₀ : 0≤U₀) (hU₁ : 0≤U₁) (hV : 0≤V)
    (hkn : ∀ k ∈ S, (k:ℝ)≤N) (hm : ∀ k ∈ S, 0 ≤ m k)
    (hM₀ : ∀ x ∈ Icc l u, (∑ k ∈ S, tiltFitTerm N k (m k) a x)≤U₀)
    (hM₁ : ∀ x ∈ Icc l u, (∑ k ∈ S, (k:ℝ)*tiltFitTerm N k (m k) a x)≤U₁)
    (hScore : ∀ x ∈ Icc l u, (∑ k ∈ S, (fitSlope N k x)^2*tiltFitTerm N k (m k) 1 x) ≤ V)
    (hL : (∑ k ∈ S, tiltFitTerm N k (m k) a l)-(∑ k ∈ S, tiltFitTerm N k (m k) 1 l) ≤ T)
    (hR : (∑ k ∈ S, tiltFitTerm N k (m k) a u)-(∑ k ∈ S, tiltFitTerm N k (m k) 1 u) ≤ T) :
    (∑ k ∈ S, tiltFitTerm N k (m k) a q)-(∑ k ∈ S, tiltFitTerm N k (m k) 1 q) ≤
      T+(a*(U₁/l^2+4*U₀/N)+V)*(u-l)^2/8 := by
  let F (b x : ℝ) := ∑ k ∈ S, tiltFitTerm N k (m k) b x
  let F₁ (b x : ℝ) := ∑ k ∈ S, (-b)*fitSlope N k x*tiltFitTerm N k (m k) b x
  let F₂ (b x : ℝ) := ∑ k ∈ S, (b^2*(fitSlope N k x)^2-b*fitAccel N k x)*tiltFitTerm N k (m k) b x
  let C := a*(U₁/l^2+4*U₀/N)+V
  have hC : 0≤C := by dsimp [C]; positivity
  have huN : u<N := by linarith

  have d₁ (b x : ℝ) (hx : x ∈ Ioo (0:ℝ) N) : HasDerivAt (F b) (F₁ b x) x := by
    have J := HasDerivAt.sum (u:=S) (fun k _ => tiltFitTerm_hasDerivAt (k:=(k:ℝ)) (m:=m k) (a:=b) hx.1 hx.2)
    have he : (∑ k ∈ S, tiltFitTerm N (k:ℝ) (m k) b) = F b := by
      funext t
      simp [F,Finset.sum_apply]
    rwa [he] at J
  have d₂ (b x : ℝ) (hx : x ∈ Ioo (0:ℝ) N) : HasDerivAt (F₁ b) (F₂ b x) x := by
    have J := HasDerivAt.sum (u:=S) (fun k _ => tiltFitTerm_slope_hasDerivAt (k:=(k:ℝ)) (m:=m k) (a:=b) hx.1 hx.2)
    have he : (∑ k ∈ S, (fun t => -b*fitSlope N (k:ℝ) t*tiltFitTerm N (k:ℝ) (m k) b t)) = F₁ b := by
      funext t
      simp [F₁,Finset.sum_apply]
    rwa [he] at J
  have hcTilt (x : ℝ) (hx : x ∈ Icc l u) : -(a*(U₁/l^2+4*U₀/N)) ≤ F₂ a x := by
    let G (k : ℕ) := tiltFitTerm N k (m k) a x
    have hG k (hk : k∈S) : 0≤G k := mul_nonneg (hm k hk) (exp_nonneg _)
    have huX : x≤N/2 := hx.2.trans hu
    have hpt : (∑ k ∈ S, (-a)*((k:ℝ)/l^2+4/N)*G k)≤F₂ a x := by
      apply Finset.sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_right _ (hG k hk)
      have hD := fitAccel_bound hN (Nat.cast_nonneg k) (hkn k hk) hll hx.1 huX
      have haD := mul_le_mul_of_nonneg_left hD ha
      have hs : 0≤a^2*(fitSlope N k x)^2 := by positivity
      linarith only [haD,hs]
    refine le_trans ?_ hpt
    have hscale₁ := div_le_div_of_nonneg_right (hM₁ x hx) (sq_nonneg l)
    have hscale₀ := mul_le_mul_of_nonneg_left (hM₀ x hx) (show 0≤4/N by positivity)
    have hsum : (∑ k ∈ S, ((k:ℝ)/l^2+4/N)*G k) ≤ U₁/l^2+4*U₀/N := by
      calc
        _ = (∑ k ∈ S, (k:ℝ)*G k)/l^2+(4/N)*(∑ k ∈ S, G k) := by
          rw [Finset.sum_div,Finset.mul_sum,← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro k hk
          ring
        _ ≤ U₁/l^2+(4/N)*U₀ := add_le_add hscale₁ hscale₀
        _ = _ := by ring
    have HH := mul_le_mul_of_nonpos_left hsum (neg_nonpos.mpr ha)
    rw [Finset.mul_sum] at HH
    convert HH using 1
    · ring
    · apply Finset.sum_congr rfl
      intro k hk
      ring
  have hcOrdinary (x : ℝ) (hx : x ∈ Icc l u) : F₂ 1 x ≤ V := by
    refine Finset.sum_le_sum (s:=S) (fun k hk => ?_) |>.trans (hScore x hx)
    have hn : 0≤fitAccel N k x := by
      unfold fitAccel
      exact add_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr (hkn k hk)) (sq_nonneg _))
    have ht : 0≤tiltFitTerm N k (m k) 1 x := mul_nonneg (hm k hk) (exp_nonneg _)
    apply mul_le_mul_of_nonneg_right _ ht
    simp only [one_pow,one_mul]
    linarith only [hn]
  have hc (x : ℝ) (hx : x ∈ Icc l u) : -C ≤ F₂ a x-F₂ 1 x := by
    dsimp only [C]
    linarith only [hcTilt x hx,hcOrdinary x hx]
  exact curvature_chord_bound (f:=F a-F 1) hlu hlq hqu hC
    (curvature_implies_convex hll huN
      (fun x hx => (d₁ a x hx).sub (d₁ 1 x hx))
      (fun x hx => (d₂ a x hx).sub (d₂ 1 x hx)) hc) hL hR

#print axioms finite_signed_curvature_chord
end AgrawalIV1
