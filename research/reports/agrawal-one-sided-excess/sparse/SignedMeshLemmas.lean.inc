

namespace AgrawalIV1
open Real BinomialAngularKL

theorem signed_tilt_factorized_cap {a d d₀ d₁ : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : 0 ≤ d) (h₀ : d₀ ≤ d) (h₁ : d ≤ d₁) :
    exp (-a*d)-exp (-d) ≤ exp (-a*d₀)*(1-exp (-(1-a)*d₁)) := by
  have he : exp (-a*d)-exp (-d)=exp (-a*d)*(1-exp (-(1-a)*d)) := by
    rw [mul_sub, ←exp_add,show -a*d+-(1-a)*d= -d by ring,mul_one]
  have hE : exp (-a*d) ≤ exp (-a*d₀) := exp_le_exp.mpr (by
    have H := mul_le_mul_of_nonneg_left h₀ ha
    linarith)
  have ho : exp (-(1-a)*d₁) ≤ exp (-(1-a)*d) := exp_le_exp.mpr (by
    have H := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ha')
    linarith)
  have hp : 0 ≤ 1-exp (-(1-a)*d) := by
    have HH : exp (-(1-a)*d) ≤ exp 0 := exp_le_exp.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) hd)
    simpa only [exp_zero,sub_nonneg] using HH
  rw [he]
  exact mul_le_mul hE (sub_le_sub_left ho _) hp (exp_nonneg _)

theorem signed_fit_mode_block_cap {n L R k : ℕ} {a q d₀ d₁ : ℝ}
    (hLn : L ≤ n) (hnR : n ≤ R) (hk : k ≤ L) (hq : 0 < q) (hqL : q < (L:ℝ))
    (ha : 0 ≤ a) (ha' : a ≤ 1) (h₀ : d₀ ≤ countKL (R:ℝ) (k:ℝ) q)
    (h₁ : countKL (L:ℝ) (k:ℝ) q ≤ d₁) :
    tiltFitTerm (n:ℝ) k (selfMode k (n-k)) a q -
      tiltFitTerm (n:ℝ) k (selfMode k (n-k)) 1 q ≤
      selfModeCap L k * (exp (-a*d₀)*(1-exp (-(1-a)*d₁))) := by
  have hLnR : (L:ℝ) ≤ n := by exact_mod_cast hLn
  have hnRR : (n:ℝ) ≤ R := by exact_mod_cast hnR
  have hkn : (k:ℝ) ≤ n := by exact_mod_cast hk.trans hLn
  have hkR : (k:ℝ) ≤ L := by exact_mod_cast hk
  have hqn := hqL.trans_le hLnR
  let D := countKL (n:ℝ) (k:ℝ) q
  have hd : 0 ≤ D := add_nonneg (poissonDev_nonneg (Nat.cast_nonneg _) hq)
    (poissonDev_nonneg (sub_nonneg.mpr hkn) (sub_pos.mpr hqn))
  have hLo : d₀ ≤ D := h₀.trans (countKL_antitone_size hkn hqn hnRR)
  have hHi : D ≤ d₁ := (countKL_antitone_size hkR hqL hLnR).trans h₁
  have hcap := signed_tilt_factorized_cap ha ha' hd hLo hHi
  have hu : 0 ≤ exp (-a*d₀)*(1-exp (-(1-a)*d₁)) := by
    apply mul_nonneg (exp_nonneg _)
    have E : exp (-(1-a)*d₁) ≤ exp 0 := exp_le_exp.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hd.trans hHi))
    simpa only [exp_zero,sub_nonneg] using E
  have hm : 0 ≤ selfMode k (n-k) := by unfold selfMode; positivity
  have H := mul_le_mul_of_nonneg_left hcap hm
  have J := mul_le_mul_of_nonneg_right (selfMode_le_cap (k:=k) hLn) hu
  unfold tiltFitTerm
  rw [← mul_sub,neg_one_mul]
  exact H.trans J

#print axioms signed_tilt_factorized_cap
#print axioms signed_fit_mode_block_cap
end AgrawalIV1


namespace AgrawalIV1
open Real Set BinomialAngularKL
open scoped BigOperators

noncomputable def signedFitExcess (N : ℝ) (m : ℕ → ℝ) (S : Finset ℕ) (a q : ℝ) : ℝ :=
  (∑ k ∈ S, tiltFitTerm N k (m k) a q) - (∑ k ∈ S, tiltFitTerm N k (m k) 1 q)

theorem signedFit_binomial_chord {n : ℕ} {l u q a U₀ U₁ T : ℝ} (S : Finset ℕ)
    (hS : S ⊆ Finset.range (n+1))
    (hn : 0<n) (hl : 0<l) (hlu : l<u) (hu : u≤(n:ℝ)/2) (hlq : l≤q) (hqu : q≤u)
    (ha : 0≤a) (hU₀ : 0≤U₀) (hU₁ : 0≤U₁)
    (hM₀ : ∀ x ∈ Icc l u, (∑ k ∈ S, tiltFitTerm (n:ℝ) k (selfMode k (n-k)) a x)≤U₀)
    (hM₁ : ∀ x ∈ Icc l u, (∑ k ∈ S, (k:ℝ)*tiltFitTerm (n:ℝ) k (selfMode k (n-k)) a x)≤U₁)
    (hL : signedFitExcess (n:ℝ) (fun k => selfMode k (n-k)) S a l ≤ T)
    (hR : signedFitExcess (n:ℝ) (fun k => selfMode k (n-k)) S a u ≤ T) :
    signedFitExcess (n:ℝ) (fun k => selfMode k (n-k)) S a q ≤
      T+(a*(U₁/l^2+4*U₀/(n:ℝ))+2/l)*(u-l)^2/8 := by
  have hN : 0 < (n:ℝ) := by exact_mod_cast hn
  have hk : ∀ k ∈ S, (k:ℝ)≤n := by
    intro k hk
    exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.1 (hS hk))
  unfold signedFitExcess at *
  exact finite_signed_curvature_chord S (fun k => selfMode k (n-k)) hN hl hlu hu hlq hqu ha hU₀ hU₁
    (by positivity) hk (by intro k _; unfold selfMode; positivity)
    hM₀ hM₁ (fun x hx => selfMode_fit_score_cover hn hl hx.1 (hx.2.trans hu) S hS) hL hR

noncomputable def oneSidedTangent (t a : ℝ) : ℝ := (tangentLine t a-1)/2

theorem oneSidedTangent_eq (t a : ℝ) :
    oneSidedTangent t a = 1/t-1-(a-t^2)/(2*t^3) := by
  by_cases ht : t=0
  · subst t
    norm_num [oneSidedTangent,tangentLine]
  unfold oneSidedTangent tangentLine
  field_simp [ht]
  ring

theorem signedFit_secant {N q t u v a : ℝ} (m : ℕ → ℝ) (S : Finset ℕ)
    (hm : ∀ k ∈ S, 0 ≤ m k) (ht : 0<t) (huv : u<v) (hua : u≤a) (hav : a≤v)
    (ha : 0<a)
    (hL : signedFitExcess N m S u q≤oneSidedTangent t u)
    (hR : signedFitExcess N m S v q≤oneSidedTangent t v) :
    signedFitExcess N m S a q ≤ 1/sqrt a-1 := by
  let d (k : ℕ) := countKL N k q
  let c := 1-2*(∑ k ∈ S, tiltFitTerm N k (m k) 1 q)
  have he (b : ℝ) :
      rateMoment (fun k => 2*m k) d S c b = 1+2*signedFitExcess N m S b q := by
    unfold rateMoment signedFitExcess
    have hsum : (∑ k ∈ S, 2*m k*exp (-b*d k)) =
        2*(∑ k ∈ S, tiltFitTerm N k (m k) b q) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      unfold tiltFitTerm d
      ring
    rw [hsum]
    dsimp [c]
    ring
  have H := secant_tangent_guard (fun k => 2*m k) d S c t u v a
    (fun k hk => mul_nonneg (by norm_num) (hm k hk)) ht huv hua hav ha
    (by rw [he]; unfold oneSidedTangent at hL; linarith only [hL])
    (by rw [he]; unfold oneSidedTangent at hR; linarith only [hR])
  rw [he] at H
  unfold rateBound at H
  rw [show (2:ℝ)/sqrt a=2*(1/sqrt a) by ring] at H
  linarith only [H]

#print axioms signedFit_binomial_chord
#print axioms oneSidedTangent_eq
#print axioms signedFit_secant
end AgrawalIV1


namespace AgrawalIV1
open Real BinomialAngularKL

theorem normalBinomialTerm_eq_mode_mass_rpow {n k : ℕ} {p a : ℝ}
    (hn : 0<n) (hk : k≤n) (hp : 0<p) (hp1 : p<1) :
    normalBinomialTerm n p a k =
      (countMass n ((k:ℝ)/(n:ℝ)) k)^(1-a)*(countMass n p k)^a := by
  have hkn : k+(n-k)=n := Nat.add_sub_of_le hk
  have hcr : (k:ℝ)+((n-k:ℕ):ℝ)=(n:ℝ) := by exact_mod_cast hkn
  let D := (n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p
  let w := countMass n p k
  have hw : 0<w := by
    unfold w countMass binMass
    rw [hkn]
    exact mul_pos (mul_pos (by exact_mod_cast Nat.choose_pos hk) (pow_pos hp _))
      (pow_pos (sub_pos.mpr hp1) _)
  have htilt := binomial_tilt p 1 k (n-k) hp hp1 (hkn.symm ▸ hn)
  simp only [hcr,one_mul,sub_self,neg_zero,zero_mul,exp_zero,mul_one] at htilt
  have hm : w*exp D = countMass n ((k:ℝ)/(n:ℝ)) k := htilt
  change w*exp ((1-a)*D) = (countMass n ((k:ℝ)/(n:ℝ)) k)^(1-a)*w^a
  rw [←hm,Real.mul_rpow hw.le (exp_nonneg _),←Real.exp_mul]
  have hc : w^(1-a)*w^a=w := by rw [←Real.rpow_add hw,show 1-a+a=1 by ring,Real.rpow_one]
  rw [show (1-a)*D=D*(1-a) by ring]
  calc
    _ = (w^(1-a)*w^a)*exp (D*(1-a)) := by rw [hc]
    _ = _ := by ring

theorem countMass_le_factorial_cap {n k : ℕ} {p : ℝ} (hk : k≤n)
    (hp : 0≤p) (hp1 : p≤1) :
    countMass n p k ≤ ((n:ℝ)*p)^k/(k.factorial:ℝ) := by
  have hkn := Nat.add_sub_of_le hk
  have hc := Nat.choose_le_pow_div (α:=ℝ) k n
  unfold countMass binMass
  rw [hkn,mul_pow]
  calc
    _ ≤ (n.choose k:ℝ)*p^k*1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ (by linarith) (by linarith)) (by positivity)
    _ ≤ _ := by
      simpa only [mul_one,div_mul_eq_mul_div] using
        mul_le_mul_of_nonneg_right hc (pow_nonneg hp k)

private theorem selfMode_symm_for_anchor (k l : ℕ) : selfMode k l = selfMode l k := by
  unfold selfMode
  rw [Nat.add_comm l k, Nat.choose_symm_add (a:=k) (b:=l)]
  ring

private theorem selfMode_side_cap {k l : ℕ} (hk : 0<k) (hkl : k≤l) :
    selfMode k l ≤ (3/5)/sqrt (k:ℝ) := by
  have hl := hk.trans_le hkl
  have hkR : 0<(k:ℝ) := by exact_mod_cast hk
  have hlR : 0<(l:ℝ) := by exact_mod_cast hl
  have hklR : (k:ℝ)≤l := by exact_mod_cast hkl
  let N := (k:ℝ)+(l:ℝ)
  have hn : 0<N := by dsimp [N]; positivity
  have h := selfMode_stirling_bound hk hl
  change selfMode k l ≤ 1/sqrt (2*π*(N*((k:ℝ)/N)*(1-(k:ℝ)/N))) at h
  have H : N*((k:ℝ)/N)*(1-(k:ℝ)/N) = (k:ℝ)*((l:ℝ)/N) := by
    dsimp [N]
    field_simp [ne_of_gt (by positivity : 0<(k:ℝ)+(l:ℝ))]
    ring
  rw [H] at h
  have hhalf : (1:ℝ)/2≤(l:ℝ)/N := (le_div_iff₀ hn).2 (by dsimp [N]; linarith)
  have hProd := mul_le_mul_of_nonneg_left hhalf (show 0≤2*π*(k:ℝ) by positivity)
  have hD : 3*(k:ℝ)≤2*π*((k:ℝ)*((l:ℝ)/N)) := by
    have H := mul_le_mul_of_nonneg_right Real.pi_gt_three.le hkR.le
    linarith only [hProd,H]
  have hRoot := Real.sqrt_le_sqrt hD
  have h₁ := one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity : 0<3*(k:ℝ))) hRoot
  have h₂ : (1:ℝ)/sqrt 3≤3/5 := by
    apply (div_le_iff₀ (sqrt_pos.2 (by norm_num))).2
    have h3 : (5:ℝ)/3 ≤ sqrt 3 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    linarith
  refine h.trans (h₁.trans ?_)
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤3)]
  have h3 : 0<sqrt (3:ℝ) := by positivity
  have hkS : 0<sqrt (k:ℝ) := by positivity
  calc
    _ = (1/sqrt 3)*(1/sqrt (k:ℝ)) := by field_simp [h3.ne',hkS.ne']
    _ ≤ (3/5)*(1/sqrt (k:ℝ)) := mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = _ := by ring

theorem selfMode_min_cap {k l : ℕ} (hk : 0<k) (hl : 0<l) :
    selfMode k l ≤ (3/5)/sqrt ((min k l:ℕ):ℝ) := by
  rcases le_total k l with h | h
  · rw [min_eq_left h]
    exact selfMode_side_cap hk h
  · rw [min_eq_right h,selfMode_symm_for_anchor]
    exact selfMode_side_cap hl h

#print axioms normalBinomialTerm_eq_mode_mass_rpow
#print axioms countMass_le_factorial_cap
#print axioms selfMode_min_cap
end AgrawalIV1

open Real

namespace AgrawalIV1

theorem rational_tilt_weight_le {m w U : ℝ} {r d : ℕ}
    (hm : 0 ≤ m) (hw : 0 ≤ w) (hU : 0 ≤ U) (hd : 0 < d) (hr : r ≤ d)
    (h : m^(d-r)*w^r ≤ U^d) :
    m^(1-(r:ℝ)/d)*w^((r:ℝ)/d) ≤ U := by
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd
  apply (pow_le_pow_iff_left₀ (by positivity) hU hd.ne').mp
  rw [mul_pow,←Real.rpow_mul_natCast hm,←Real.rpow_mul_natCast hw]
  have h₀ : (1-(r:ℝ)/d)*(d:ℝ)=((d-r:ℕ):ℝ) := by
    rw [Nat.cast_sub hr]
    field_simp [hdR.ne']
  have h₁ : ((r:ℝ)/d)*(d:ℝ)=(r:ℝ) := by field_simp [hdR.ne']
  rw [h₀,h₁,Real.rpow_natCast,Real.rpow_natCast]
  exact h

#print axioms rational_tilt_weight_le
end AgrawalIV1
