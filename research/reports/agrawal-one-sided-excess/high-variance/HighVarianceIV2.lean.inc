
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
open BinomialAngularKL
open Real Set
open scoped BigOperators
theorem normal_binomial_signed_window {n : ℕ} {p b : ℝ} (hn : 0 < n)
    (hp : 0 < p) (hp' : p ≤ 1/2) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (T : Finset ℕ) (hT : T ⊆ Finset.range (n+1))
    (hSign : (∀ k ∈ T, (n:ℝ)*p ≤ (k:ℝ)) ∨ (∀ k ∈ T, (k:ℝ) ≤ (n:ℝ)*p)) :
    sqrt b*(∑ k ∈ T, normalBinomialTerm n p b k) ≤
      1/2 + b*(1/sqrt ((n:ℝ)*(p*(1-p))))^2/10 + sqrt b*(1/sqrt ((n:ℝ)*(p*(1-p))))/5 +
      (52/45)*(1/sqrt ((n:ℝ)*(p*(1-p))))/sqrt b + (13/15)*(1/sqrt ((n:ℝ)*(p*(1-p))))^2 +
      2*exp (-(b*(sqrt ((n:ℝ)*(p*(1-p))))^2/24))/sqrt b := by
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
  have hB : ∑ k ∈ B, f k ≤ (2/b)*exp (-b*(s^2/24)) := by
    have hsubset : B ⊆ S.filter (fun k => s^2/24 ≤ N*bernKL ((k:ℝ)/N) p) := by
      intro k hk
      have hkS := hT (Finset.mem_filter.1 hk).1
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
  have hsplit : (∑ k ∈ A, f k)+(∑ k ∈ B, f k) = ∑ k ∈ T, f k :=
    Finset.sum_filter_add_sum_filter_not T I f
  have H := add_le_add hnormal htail
  rw [← mul_add,hsplit] at H
  exact H

#print axioms normal_binomial_signed_window
end AgrawalIV1


namespace AgrawalIV1
open Real

noncomputable def signedNormalError (s b : ℝ) : ℝ :=
  b*(1/s)^2/10+sqrt b*(1/s)/5+(52/45)*(1/s)/sqrt b+
    (13/15)*(1/s)^2+2*exp (-(b*s^2/24))/sqrt b

private theorem exp_neg_bound_of_half_le {y L : ℝ} (hL : 0 ≤ L) (h : L ≤ y/2) :
    exp (-y) ≤ (1/(1+L))^2 := by
  have h1 : 0 < 1+L := by linarith
  have he : 1+L ≤ exp (y/2) := (by linarith : 1+L ≤ 1+y/2) |>.trans (by
    have H := Real.add_one_le_exp (y/2)
    linarith)
  have hn : exp (-(y/2)) ≤ 1/(1+L) := by
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le h1 he
  have H := pow_le_pow_left₀ (Real.exp_nonneg _) hn 2
  rw [pow_two, ← Real.exp_add] at H
  convert H using 2 <;> ring

private theorem signedNormalError_bound {s b t L : ℝ}
    (hs : 512 ≤ s) (hb : 0 < b) (hb1 : b ≤ 1)
    (ht : 0 < t) (htb : t ≤ sqrt b) (hL : 0 ≤ L) (hBL : L ≤ b*s^2/48) :
    signedNormalError s b ≤ (1/512)^2/10+(1/512)/5+
      (52/45)*(1/512)/t+(13/15)*(1/512)^2+2*(1/(1+L))^2/t := by
  have h0 : 0 < s := by linarith
  have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<512) hs
  have hpos : 0 ≤ 1/s := by positivity
  have h2 := pow_le_pow_left₀ hpos h 2
  have hsqrt := Real.sqrt_le_sqrt hb1
  rw [Real.sqrt_one] at hsqrt
  have hT : 1/sqrt b ≤ 1/t := one_div_le_one_div_of_le ht htb
  have he := exp_neg_bound_of_half_le hL (by linarith only [hBL] : L ≤ (b*s^2/24)/2)
  unfold signedNormalError
  have a := div_le_div_of_nonneg_right
    (mul_le_mul hb1 h2 (by positivity) (by norm_num)) (by norm_num : (0:ℝ)≤10)
  have c := div_le_div_of_nonneg_right
    (mul_le_mul hsqrt h hpos (by norm_num)) (by norm_num : (0:ℝ)≤5)
  have d := mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤52/45))
    hT (by positivity) (by positivity)
  have e := mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ)≤13/15)
  have f := mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ)≤2))
    hT (by positivity) (by positivity)
  simp only [mul_one,one_mul] at a c
  simp only [div_eq_mul_inv,one_mul] at a c d e f ⊢
  exact add_le_add (add_le_add (add_le_add (add_le_add a c) d) e) f

theorem signedNormalError_small {s b : ℝ} (hs : 512 ≤ s) (hb : (1:ℝ)/169 ≤ b) (hb1 : b ≤ 1) :
    signedNormalError s b ≤ 1/8 := by
  have hsq : (512:ℝ)^2 ≤ s^2 := pow_le_pow_left₀ (by norm_num) hs 2
  have hB := mul_le_mul hb hsq (by positivity) (by linarith : 0 ≤ b)
  have ht := Real.sqrt_le_sqrt hb
  have hs0 : sqrt ((1:ℝ)/169) = 1/13 := by
    rw [← Real.sqrt_sq (show (0:ℝ) ≤ 1/13 by norm_num)]
    norm_num
  rw [hs0] at ht
  refine (signedNormalError_bound (t:=1/13) (L:=32) hs (by linarith) hb1
    (by norm_num) ht (by norm_num) (by norm_num at hB; linarith)).trans ?_
  norm_num

theorem signedNormalError_large {s b : ℝ} (hs : 512 ≤ s) (hb : (1:ℝ)/4 ≤ b) (hb1 : b ≤ 1) :
    signedNormalError s b ≤ 1/128 := by
  have hsq : (512:ℝ)^2 ≤ s^2 := pow_le_pow_left₀ (by norm_num) hs 2
  have hB := mul_le_mul hb hsq (by positivity) (by linarith : 0 ≤ b)
  have ht := Real.sqrt_le_sqrt hb
  have hs0 : sqrt ((1:ℝ)/4) = 1/2 := by
    rw [← Real.sqrt_sq (show (0:ℝ) ≤ 1/2 by norm_num)]
    norm_num
  rw [hs0] at ht
  refine (signedNormalError_bound (t:=1/2) (L:=512) hs (by linarith) hb1
    (by norm_num) ht (by norm_num) (by norm_num at hB; linarith)).trans ?_
  norm_num

#print axioms signedNormalError_small
#print axioms signedNormalError_large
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
      (1+sqrt a)/2+signedNormalError (sqrt ((n:ℝ)*(p*(1-p)))) a+
          sqrt a*signedNormalError (sqrt ((n:ℝ)*(p*(1-p)))) 1 := by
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
  have haA : sqrt a*(∑ k ∈ A, normalBinomialTerm n p a k) ≤ 1/2+signedNormalError s a := by
    have H := normal_binomial_signed_window hn hp hp' ha ha1 A (Finset.filter_subset _ _) hA
    unfold signedNormalError s
    linarith only [H]
  have hbB : (∑ k ∈ B, countMass n p k) ≤ 1/2+signedNormalError s 1 := by
    have H := normal_binomial_signed_window hn hp hp' (by norm_num : (0:ℝ)<1) le_rfl B (Finset.filter_subset _ _) hB
    simp only [Real.sqrt_one,one_mul,normalBinomialTerm,sub_self,zero_mul,Real.exp_zero,mul_one] at H
    unfold signedNormalError s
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
    (hs : 512 ≤ sqrt ((n:ℝ)*(p*(1-p))))
    (P : ℕ → Prop)
    (hSign : ((∀ k, P k → (n:ℝ)*p ≤ (k:ℝ)) ∧ (∀ k, ¬P k → (k:ℝ) ≤ (n:ℝ)*p)) ∨
      ((∀ k, P k → (k:ℝ) ≤ (n:ℝ)*p) ∧ (∀ k, ¬P k → (n:ℝ)*p ≤ (k:ℝ)))) :
    signedMoment n p a P ≤ 1/sqrt a := by
  let s := sqrt ((n:ℝ)*(p*(1-p)))
  have has : 0 < sqrt a := sqrt_pos.2 (by linarith)
  have hg := signedMoment_normalized (a:=a) hn hp hp' (by linarith) (by linarith) P hSign
  have h1 := signedNormalError_large (b:=1) hs (by norm_num) le_rfl
  have hmax : sqrt a ≤ 15/16 := by
    apply (Real.sqrt_le_left (by norm_num)).2
    linarith
  have h1' := mul_le_mul_of_nonneg_left h1 has.le
  apply (le_div_iff₀ has).2
  rw [mul_comm]
  by_cases H : a ≤ 1/4
  · have hA := signedNormalError_small hs ha (by linarith)
    have hS : sqrt a ≤ 1/2 := (Real.sqrt_le_left (by norm_num)).2 (by linarith)
    linarith only [hg,hA,hS,h1']
  · have hA := signedNormalError_large hs (le_of_lt (not_le.mp H)) (by linarith)
    linarith only [hg,hA,hmax,h1']

theorem signedMoment_anchor_normal {n : ℕ} {p : ℝ} (hn : 0 < n)
    (hp : 0 < p) (hp' : p ≤ 1/2) (hs : 512 ≤ sqrt ((n:ℝ)*(p*(1-p))))
    (P : ℕ → Prop)
    (hSign : ((∀ k, P k → (n:ℝ)*p ≤ (k:ℝ)) ∧ (∀ k, ¬P k → (k:ℝ) ≤ (n:ℝ)*p)) ∨
      ((∀ k, P k → (k:ℝ) ≤ (n:ℝ)*p) ∧ (∀ k, ¬P k → (n:ℝ)*p ≤ (k:ℝ)))) :
    signedMoment n p (7/8) P ≤ 17/16 := by
  have hg := signedMoment_normalized (a:=7/8) hn hp hp' (by norm_num) (by norm_num) P hSign
  have h1 := signedNormalError_large (b:=1) hs (by norm_num) le_rfl
  have hA := signedNormalError_large (b:=7/8) hs (by norm_num) (by norm_num)
  have hlow : 11/12 ≤ sqrt ((7:ℝ)/8) := by
    apply (Real.le_sqrt (by norm_num) (by norm_num)).2
    norm_num
  have hhigh : sqrt ((7:ℝ)/8) ≤ 1 := by simpa using Real.sqrt_le_sqrt (show (7:ℝ)/8 ≤ 1 by norm_num)
  have hpos : 0 < sqrt ((7:ℝ)/8) := by positivity
  have h1' := mul_le_mul_of_nonneg_left h1 hpos.le
  refine le_of_mul_le_mul_left (show sqrt ((7:ℝ)/8)*signedMoment n p (7/8) P ≤ sqrt ((7:ℝ)/8)*(17/16) from ?_) hpos
  nlinarith only [hg,h1',hA,hlow,hhigh]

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
    (hs : 512 ≤ sqrt ((n:ℝ)*(p*(1-p)))) :
    signedHighMoment n p x ≤ 1/sqrt (1-x) := by
  have ha : ((1:ℝ)/169) ≤ 1-x := by linarith
  have ha' : 1-x ≤ (7:ℝ)/8 := by linarith
  by_cases hp' : p ≤ 1/2
  · exact signedMoment_middle_normal hn hp hp' ha ha' hs _
      (Or.inl ⟨fun _ h => h.le,fun _ h => le_of_not_gt h⟩)
  · rw [signedHighMoment_reflect hn]
    have hs' : 512 ≤ sqrt ((n:ℝ)*((1-p)*(1-(1-p)))) := by
      rw [show 1-(1-p)=p by ring, mul_comm (1-p) p]
      exact hs
    exact signedMoment_middle_normal hn (by linarith) (by linarith) ha ha' hs' _
      (Or.inr ⟨fun _ h => h.le,fun _ h => le_of_not_gt h⟩)

theorem agrawal_IV2_normal_anchor {n : ℕ} {p : ℝ} (hn : 0 < n)
    (hp : 0 < p) (hp1 : p < 1)
    (hs : 512 ≤ sqrt ((n:ℝ)*(p*(1-p)))) :
    signedHighMoment n p (1/8) ≤ 17/16 := by
  by_cases hp' : p ≤ 1/2
  · unfold signedHighMoment
    rw [show (1:ℝ)-1/8=7/8 by norm_num]
    exact signedMoment_anchor_normal hn hp hp' hs _
      (Or.inl ⟨fun _ h => h.le,fun _ h => le_of_not_gt h⟩)
  · rw [signedHighMoment_reflect hn,show (1:ℝ)-1/8=7/8 by norm_num]
    have hs' : 512 ≤ sqrt ((n:ℝ)*((1-p)*(1-(1-p)))) := by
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
    (hs : 512 ≤ sqrt ((n:ℝ)*(p*(1-p)))) :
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

open Real
namespace AgrawalIV1

noncomputable def signedExcessKernel (a d : ℝ) : ℝ := exp (-a*d)-exp (-d)

noncomputable def signedExcessKernel' (a d : ℝ) : ℝ := exp (-d)-a*exp (-a*d)

theorem signedExcessKernel_hasDerivAt {a d : ℝ} :
    HasDerivAt (signedExcessKernel a) (signedExcessKernel' a d) d := by
  have h := (((hasDerivAt_id d).const_mul (-a)).exp).sub ((hasDerivAt_id d).neg.exp)
  convert h using 1
  · funext x
    simp only [signedExcessKernel,Pi.sub_apply,id_eq,Pi.neg_apply]
  · simp only [signedExcessKernel', id_eq,Pi.neg_apply]
    ring

theorem signedExcessKernel'_hasDerivAt {a d : ℝ} :
    HasDerivAt (signedExcessKernel' a) (a^2*exp (-a*d)-exp (-d)) d := by
  have h := ((hasDerivAt_id d).neg.exp).sub ((((hasDerivAt_id d).const_mul (-a)).exp).const_mul a)
  convert h using 1
  · funext x
    simp only [signedExcessKernel',Pi.sub_apply,id_eq,Pi.neg_apply,neg_mul]
  · simp only [id_eq,Pi.neg_apply]
    ring

theorem composed_signedExcess_first {D : ℝ → ℝ} {q d a : ℝ}
    (hD : HasDerivAt D d q) :
    HasDerivAt (fun v => signedExcessKernel a (D v)) (signedExcessKernel' a (D q)*d) q :=
  signedExcessKernel_hasDerivAt.comp q hD

theorem composed_signedExcess_second_lower {D D' : ℝ → ℝ} {q d₂ a : ℝ}
    (hD : HasDerivAt D (D' q) q) (hD' : HasDerivAt D' d₂ q) (hd₂ : 0 ≤ d₂) :
    ∃ F₂, HasDerivAt (fun v => signedExcessKernel' a (D v)*D' v) F₂ q ∧
      -exp (-D q)*(D' q)^2-a*exp (-a*D q)*d₂ ≤ F₂ := by
  have h := (signedExcessKernel'_hasDerivAt (a:=a).comp q hD).mul hD'
  refine ⟨_,h,?_⟩
  simp only [Function.comp_apply,signedExcessKernel']
  have h₁ : 0 ≤ a^2*exp (-a*D q)*(D' q)^2 := by positivity
  have h₂ : 0 ≤ exp (-D q)*d₂ := by positivity
  nlinarith only [h₁,h₂]

#print axioms composed_signedExcess_first
#print axioms composed_signedExcess_second_lower
end AgrawalIV1


namespace AgrawalIV1
open Real BinomialAngularKL
open scoped BigOperators

/-- The negative curvature from the untilted mass is exactly controlled
by the binomial Fisher information for the intensity parameter. -/
theorem signed_excess_untilted_curvature {n : ℕ} {p : ℝ}
    (hn : 0 < n) (hp : 0 < p) (hp' : p < 1)
    (S : Finset ℕ) (hS : S ⊆ Finset.range (n+1)) :
    (∑ k ∈ S, countMass n p k *
      ((((n:ℝ)*p-(k:ℝ))/((n:ℝ)*p*(1-p)))^2)) ≤
      1/((n:ℝ)*p*(1-p)) := by
  let v := (n:ℝ)*p*(1-p)
  have hv : 0 < v := mul_pos (mul_pos (by exact_mod_cast hn) hp) (sub_pos.mpr hp')
  refine (Finset.sum_le_sum_of_subset_of_nonneg hS (fun k _ _ =>
    mul_nonneg (countMass_nonneg n k hp.le hp'.le) (sq_nonneg _))).trans ?_
  change (∑ k ∈ Finset.range (n+1), countMass n p k * ((((n:ℝ)*p-(k:ℝ))/v)^2)) ≤ 1/v
  have h : (∑ k ∈ Finset.range (n+1), countMass n p k * ((((n:ℝ)*p-(k:ℝ))/v)^2)) =
      (∑ k ∈ Finset.range (n+1), countMass n p k * ((k:ℝ)-(n:ℝ)*p)^2)/v^2 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    rw [div_pow,← mul_div_assoc]
    congr 2
    ring
  rw [h,binomial_count_variance]
  change v/v^2 ≤ 1/v
  apply le_of_eq
  field_simp [hv.ne']

#print axioms signed_excess_untilted_curvature
end AgrawalIV1
