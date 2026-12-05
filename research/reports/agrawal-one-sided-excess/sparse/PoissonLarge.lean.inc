

namespace AgrawalIV1
open Real

theorem poissonDev_fit_mono_below {k q r : ℝ} (hq : 0 < q) (hqr : q ≤ r) (hrk : r ≤ k) :
    poissonDev k r ≤ poissonDev k q := by
  have hr := hq.trans_le hqr
  have hk := hr.trans_le hrk
  have h := Real.log_le_sub_one_of_pos (div_pos hq hr)
  rw [log_div hq.ne' hr.ne'] at h
  have hBound : 1-q/r ≤ log r-log q := by linarith
  have H := mul_le_mul_of_nonneg_left hBound hk.le
  have H' := mul_le_mul_of_nonneg_right hrk (sub_nonneg.mpr ((div_le_one hr).2 hqr))
  have he : r*(1-q/r)=r-q := by field_simp [hr.ne']
  rw [he] at H'
  unfold poissonDev
  rw [log_div hk.ne' hr.ne',log_div hk.ne' hq.ne']
  nlinarith only [H,H']

theorem poissonDev_obs_mono_below {q x y : ℝ} (hq : 0 < q) (hx : 0 ≤ x)
    (hxy : x ≤ y) (hyw : y ≤ q) :
    poissonDev y q ≤ poissonDev x q := by
  rcases eq_or_lt_of_le hx with h | hx0
  · subst x
    have hy : 0 ≤ y := hxy
    have hl := Real.log_nonpos (div_nonneg hy hq.le) ((div_le_one hq).2 hyw)
    have H := mul_nonpos_of_nonneg_of_nonpos hy hl
    unfold poissonDev
    simp only [zero_div,zero_mul,zero_sub,zero_add]
    linarith only [H,hy]
  have hy0 := hx0.trans_le hxy
  have he : poissonDev x q-poissonDev y q = poissonDev x y+(x-y)*log (y/q) := by
    unfold poissonDev
    rw [log_div hx0.ne' hq.ne',log_div hy0.ne' hq.ne',log_div hx0.ne' hy0.ne']
    ring
  have hh : 0 ≤ poissonDev x y+(x-y)*log (y/q) :=
    add_nonneg (poissonDev_nonneg hx0.le hy0)
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxy)
        (Real.log_nonpos (by positivity) ((div_le_one hq).2 hyw)))
  linarith only [he,hh]

theorem poissonDev_tail_ge_sixth {k q : ℝ} (hq : 0 < q) (h : q ≤ k/2) :
    k/6 ≤ poissonDev k q := by
  have hk : 0 < k := by linarith
  have H := poissonDev_fit_mono_below hq h (show k/2≤k by linarith)
  apply le_trans _ H
  unfold poissonDev
  rw [show k/(k/2)=2 by field_simp [hk.ne']]
  have hlog : (2:ℝ)/3 ≤ log 2 := by
    have ht := (atanh3_bounds (q:=1/3) (by norm_num) (by norm_num)).1
    have HH : log (1+1/3:ℝ)-log (1-1/3:ℝ)=log 2 := by
      rw [←log_div (by norm_num) (by norm_num)]
      norm_num
    rw [HH] at ht
    norm_num [atanh3] at ht
    linarith
  have hpos := mul_le_mul_of_nonneg_left hlog hk.le
  linarith only [hpos]

#print axioms poissonDev_fit_mono_below
#print axioms poissonDev_obs_mono_below
#print axioms poissonDev_tail_ge_sixth
end AgrawalIV1


namespace AgrawalIV1
open Real BinomialAngularKL
open scoped BigOperators

noncomputable def poissonSignedWeight (q a : ℝ) (k : ℕ) : ℝ :=
  poissonMode k*(exp (-a*poissonDev (k:ℝ) q)-exp (-poissonDev (k:ℝ) q))

theorem binomial_poisson_factor_655360 {n : ℕ} (hn : 655360 ≤ n) :
    ((n:ℝ)/((n:ℝ)-65536))*sqrt ((n:ℝ)/((n:ℝ)-65536)) ≤ 19/16 := by
  have hN : (655360:ℝ) ≤ n := by exact_mod_cast hn
  let c : ℝ := (n:ℝ)/((n:ℝ)-65536)
  have hc : c ≤ 10/9 := (div_le_iff₀ (by linarith : 0<(n:ℝ)-65536)).2 (by linarith)
  have hS : sqrt c ≤ 17/16 :=
    (Real.sqrt_le_left (by norm_num)).2 (by linarith)
  exact (mul_le_mul hc hS (sqrt_nonneg _) (by norm_num)).trans (by norm_num)

theorem binomial_poisson_tail_budget {a : ℝ} (ha : (1:ℝ)/169 ≤ a) :
    (1/a)*exp (-a*((65536:ℝ)/6)) ≤ 1/(2:ℝ)^56 := by
  have h0 : 0<a := by linarith
  have hA : 1/a ≤ 169 := (div_le_iff₀ h0).2 (by linarith)
  have hD : 64 ≤ a*((65536:ℝ)/6) := by linarith
  have he := exp_le_exp.mpr (neg_le_neg hD)
  have hBase : (2:ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hBase 64
  have heq : (exp 1)^64=exp (64:ℝ) := by rw [←Real.exp_nat_mul]; norm_num
  rw [heq] at hpow
  have hExp : exp (-64:ℝ) ≤ 1/(2:ℝ)^64 := by
    rw [Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by positivity) hpow
  have hb : (169:ℝ)*(1/(2:ℝ)^64) ≤ 1/(2:ℝ)^56 := by norm_num
  simpa only [neg_mul] using (mul_le_mul hA (he.trans hExp) (exp_nonneg _) (by norm_num : (0:ℝ) ≤ 169)).trans hb

/-- Conditional only on the truncated signed Poisson numerical guard. -/
theorem signed_binomial_large_from_poisson {n : ℕ} {p a T : ℝ}
    (hn : 655360 ≤ n) (hp : 0<p) (hp1 : p<1) (hq : (n:ℝ)*p ≤ 32768)
    (ha : 1/169 ≤ a) (ha1 : a ≤ 1) (hT : 1/16 ≤ T)
    (S : Finset ℕ) (hS : S ⊆ Finset.range (n+1))
    (hSign : (∀ k ∈ S, (n:ℝ)*p ≤ (k:ℝ)) ∨ (∀ k ∈ S, (k:ℝ) ≤ (n:ℝ)*p))
    (hPoisson : (∑ k ∈ S.filter (fun k => k ≤ 65536),poissonSignedWeight ((n:ℝ)*p) a k) ≤ (5/6)*T) :
    (∑ k ∈ S, (normalBinomialTerm n p a k-countMass n p k)) ≤ T := by
  classical
  let q : ℝ := (n:ℝ)*p
  let c : ℝ := (n:ℝ)/((n:ℝ)-65536)
  let A := S.filter (fun k => k ≤ 65536)
  let B := S.filter (fun k => ¬ k ≤ 65536)
  let f (k : ℕ) := normalBinomialTerm n p a k-countMass n p k
  have hn0 : 0<n := by omega
  have hN : (655360:ℝ) ≤ n := by exact_mod_cast hn
  have hc0 : 0 ≤ c := by dsimp [c]; exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hc : 0 ≤ c*sqrt c := mul_nonneg hc0 (sqrt_nonneg _)
  have hQ : 0<q := mul_pos (by exact_mod_cast hn0) hp
  have ha0 : 0<a := by linarith
  have hTop : (∑ k ∈ A,f k) ≤ (95/96)*T := by
    have hpt (k : ℕ) (hk : k ∈ A) : f k ≤ (c*sqrt c)*poissonSignedWeight q a k := by
      obtain ⟨hkS,hkM⟩ := Finset.mem_filter.1 hk
      have hkN := Nat.le_of_lt_succ (Finset.mem_range.1 (hS hkS))
      have hkR : (k:ℝ) ≤ 65536 := by exact_mod_cast hkM
      have H := binomial_signed_poisson_term_transfer (n:=n) (k:=k) (M:=65536) (a:=a)
        hQ (hq.trans (by norm_num)) hkR (by linarith) ha0.le ha1
      have hF := selfMode_fit_eq_normal (a:=a) hn0 hkN hp hp1
      have hF1 := selfMode_fit_eq_normal (a:=1) hn0 hkN hp hp1
      simp only [normalBinomialTerm,sub_self,zero_mul,exp_zero,mul_one] at hF1
      rw [hF,hF1] at H
      exact H
    have hsum := Finset.sum_le_sum hpt
    rw [←Finset.mul_sum] at hsum
    refine hsum.trans ((mul_le_mul_of_nonneg_left hPoisson hc).trans ?_)
    have H := mul_le_mul_of_nonneg_right (binomial_poisson_factor_655360 hn)
      (show 0 ≤ (5/6:ℝ)*T by linarith)
    convert H using 1 <;> ring
  have hTail : (∑ k ∈ B,f k) ≤ 1/(2:ℝ)^56 := by
    let L : ℝ := 65536/6
    have hIncl : B ⊆ S.filter (fun k : ℕ => L ≤ (n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p) := by
      intro k hk
      obtain ⟨hkS,hgt⟩ := Finset.mem_filter.1 hk
      have hRK : (65536:ℝ) ≤ k := by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge hgt))
      have hkN := Nat.le_of_lt_succ (Finset.mem_range.1 (hS hkS))
      have hkR : (k:ℝ) ≤ n := by exact_mod_cast hkN
      have hP : (k:ℝ)/6 ≤ poissonDev (k:ℝ) q := poissonDev_tail_ge_sixth hQ (by linarith)
      have hRest : 0 ≤ poissonDev ((n:ℝ)-k) ((n:ℝ)-q) :=
        poissonDev_nonneg (sub_nonneg.mpr hkR) (by linarith)
      refine Finset.mem_filter.2 ⟨hkS,?_⟩
      have he := countKL_eq_bernKL_formula (k:=(k:ℝ)) (l:=q) (show 0<(n:ℝ) by linarith)
      have hf : q/(n:ℝ)=p := by dsimp [q]; field_simp
      rw [hf] at he
      change countKL (n:ℝ) k q = (n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p at he
      rw [←he]
      unfold countKL
      dsimp [L]
      linarith only [hRK,hP,hRest]
    have hmass (k : ℕ) : 0 ≤ countMass n p k := countMass_nonneg n k hp.le hp1.le
    refine (Finset.sum_le_sum (fun k _ => sub_le_self _ (hmass k))).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg hIncl (fun k _ _ =>
      mul_nonneg (hmass k) (exp_nonneg _))).trans ?_
    have H := binomial_tilt_signed_tail_le (L:=L) hn0 hp hp1 ha0 ha1 S hS hSign
    exact H.trans (binomial_poisson_tail_budget ha)
  have hsplit : (∑ k ∈ A,f k)+(∑ k ∈ B,f k)=∑ k ∈ S,f k :=
    Finset.sum_filter_add_sum_filter_not S (fun k => k ≤ 65536) f
  have H := add_le_add hTop hTail
  rw [hsplit] at H
  dsimp only [f] at H
  have hmargin : 1/(2:ℝ)^56 ≤ T/96 := (by norm_num : (1:ℝ)/(2:ℝ)^56 ≤ (1/16:ℝ)/96).trans
    (div_le_div_of_nonneg_right hT (by norm_num))
  have htarget : (95/96:ℝ)*T+1/(2:ℝ)^56 ≤ T := calc
    _ ≤ (95/96:ℝ)*T+T/96 := add_le_add le_rfl hmargin
    _ = T := by ring
  exact H.trans htarget

#print axioms binomial_poisson_factor_655360
#print axioms binomial_poisson_tail_budget
#print axioms signed_binomial_large_from_poisson
end AgrawalIV1


namespace AgrawalIV1
open Real

theorem inv_sqrt_two_pi_cap : 1/sqrt (2*π) ≤ (2:ℝ)/5 := by
  have hp : 0 < 2*π := by positivity
  have hs : (5:ℝ)/2 ≤ sqrt (2*π) := (Real.le_sqrt (by norm_num) hp.le).2
    (by linarith [Real.pi_gt_d2])
  apply (div_le_iff₀ (sqrt_pos.2 hp)).2
  linarith only [hs]

theorem poissonMode_integer_sqrt_cap {k : ℕ} (hk : 0 < k) :
    poissonMode k ≤ (2/5)/sqrt (k:ℝ) := by
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  have hP : 0 < sqrt (2*π*(k:ℝ)) := by positivity
  have H := (le_div_iff₀ hP).2 (poissonMode_mul_sqrt_le_one hk)
  refine H.trans ?_
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2*π)]
  have hs : 0 < sqrt (k:ℝ) := sqrt_pos.2 hkR
  have hc : 0 < sqrt (2*π) := by positivity
  calc
    _ = (1/sqrt (2*π))*(1/sqrt (k:ℝ)) := by field_simp [hs.ne',hc.ne']
    _ ≤ (2/5)*(1/sqrt (k:ℝ)) := mul_le_mul_of_nonneg_right inv_sqrt_two_pi_cap (by positivity)
    _ = _ := by ring

theorem selfMode_integer_sqrt_cap {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    selfMode k l ≤ (2/5)*sqrt (((k:ℝ)+(l:ℝ))/((k:ℝ)*(l:ℝ))) := by
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  have hlR : 0 < (l:ℝ) := by exact_mod_cast hl
  let N : ℝ := (k:ℝ)+(l:ℝ)
  let v : ℝ := (k:ℝ)*(l:ℝ)/N
  have hN : 0 < N := by dsimp [N]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have H := selfMode_stirling_bound hk hl
  change selfMode k l ≤ 1/sqrt (2*π*(N*((k:ℝ)/N)*(1-(k:ℝ)/N))) at H
  have hV : N*((k:ℝ)/N)*(1-(k:ℝ)/N)=v := by dsimp [N,v]; field_simp [hN.ne'] <;> ring
  rw [hV,Real.sqrt_mul (by positivity : 0 ≤ 2*π)] at H
  have hh : 0 < sqrt (2*π) := by positivity
  have hS : 0 < sqrt v := sqrt_pos.2 hv
  have hRoot : (1:ℝ)/sqrt v = sqrt (N/((k:ℝ)*(l:ℝ))) := by
    rw [←sqrt_one,←Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1)]
    congr 1
    dsimp [v]
    field_simp
  change selfMode k l ≤ (2/5)*sqrt (N/((k:ℝ)*(l:ℝ)))
  rw [←hRoot]
  refine H.trans ?_
  calc
    _ = (1/sqrt (2*π))*(1/sqrt v) := by field_simp [hh.ne',hS.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right inv_sqrt_two_pi_cap (by positivity)

theorem q_cap_128_of_variance {N q : ℝ} (hN : 0<N) (hq : 0 ≤ q) (hqn : q ≤ N/2)
    (hv : q*(1-q/N) ≤ 16384) : q ≤ 32768 := by
  have hfrac : q/N ≤ 1/2 := (div_le_iff₀ hN).2 (by linarith)
  have HH := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ 1-q/N by linarith) hq
  linarith only [HH,hv]

theorem q_cap_65536_disc {L N q : ℝ} (hL : 65536 ≤ L) (hLN : L ≤ N)
    (hq : 0 ≤ q) (hqc : q ≤ 32768) (hv : q*(1-q/N) ≤ 16384) :
    q ≤ (L-sqrt (L*(L-65536)))/2 := by
  have hl : 0<L := by linarith
  have hN : 0<N := hl.trans_le hLN
  have hh : q/N ≤ q/L := div_le_div_of_nonneg_left hq hl hLN
  have Hq := mul_le_mul_of_nonneg_left (sub_le_sub_left hh 1) hq
  have H := mul_le_mul_of_nonneg_left (Hq.trans hv) hl.le
  have he : L*(q*(1-q/L))=q*(L-q) := by field_simp [hl.ne'] <;> ring
  rw [he] at H
  have hsq : L*(L-65536) ≤ (L-2*q)^2 := by nlinarith only [H]
  have hroot : sqrt (L*(L-65536)) ≤ L-2*q := (sqrt_le_left (by linarith)).2 hsq
  linarith only [hroot]

#print axioms poissonMode_integer_sqrt_cap
#print axioms selfMode_integer_sqrt_cap
#print axioms q_cap_128_of_variance
#print axioms q_cap_65536_disc
end AgrawalIV1


namespace AgrawalIV1
open Real

private theorem log_ratio_as_ours {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : y ≤ x) :
    let z := (x-y)/(x+y)
    2*atanh3 z ≤ log (x/y) ∧ log (x/y) ≤ 2*(atanh3 z+z^7/(7*(1-z^2))) := by
  let z := (x-y)/(x+y)
  have h := atanh3_bounds (q:=z) (div_nonneg (sub_nonneg.mpr hxy) (by positivity))
    ((div_lt_one (by positivity : 0 < x+y)).2 (by linarith))
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hxy) (by positivity)
  have h1 : 0 < 1+z := by linarith
  have h2 : 0 < 1-z := by
    dsimp [z]
    exact sub_pos.mpr ((div_lt_one (by positivity : 0 < x+y)).2 (by linarith))
  have he : x/y=(1+z)/(1-z) := by
    apply (div_eq_div_iff hy.ne' h2.ne').2
    dsimp [z]
    field_simp [show x+y ≠ 0 by positivity]
    ring
  change 2*atanh3 z ≤ log (x/y) ∧ log (x/y) ≤ 2*(atanh3 z+z^7/(7*(1-z^2)))
  rw [he,log_div h1.ne' h2.ne']
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

theorem poissonDev_rounded_right_bounds {k q : ℝ} (hq : 0 < q) (hkq : q ≤ k) :
    let z := (k-q)/(k+q)
    let center := 2*k*atanh3 z-k+q
    center ≤ poissonDev k q ∧ poissonDev k q ≤ center+2*k*z^7/(7*(1-z^2)) := by
  have hk := hq.trans_le hkq
  let z := (k-q)/(k+q)
  have L := log_ratio_as_ours hk hq hkq
  dsimp only at L
  have hL := mul_le_mul_of_nonneg_left L.1 hk.le
  have hU := mul_le_mul_of_nonneg_left L.2 hk.le
  unfold poissonDev
  change 2*k*atanh3 z-k+q ≤ k*log (k/q)-k+q ∧
    k*log (k/q)-k+q ≤ 2*k*atanh3 z-k+q+2*k*z^7/(7*(1-z^2))
  constructor
  · linarith only [hL]
  · have he : k*(2*(atanh3 z+z^7/(7*(1-z^2)))) =
        2*k*atanh3 z+2*k*z^7/(7*(1-z^2)) := by ring
    change k*log (k/q) ≤ k*(2*(atanh3 z+z^7/(7*(1-z^2)))) at hU
    rw [he] at hU
    linarith only [hU]

theorem poissonDev_rounded_left_bounds {k q : ℝ} (hk : 0 < k) (hkq : k ≤ q) :
    let z := (q-k)/(q+k)
    let center := -2*k*atanh3 z-k+q
    center-2*k*z^7/(7*(1-z^2)) ≤ poissonDev k q ∧ poissonDev k q ≤ center := by
  have hq := hk.trans_le hkq
  let z := (q-k)/(q+k)
  have L := log_ratio_as_ours hq hk hkq
  dsimp only at L
  have hh : log (k/q)= -log (q/k) := by rw [log_div hk.ne' hq.ne',log_div hq.ne' hk.ne']; ring
  have hL := mul_le_mul_of_nonneg_left L.1 hk.le
  have hU := mul_le_mul_of_nonneg_left L.2 hk.le
  unfold poissonDev
  rw [hh]
  change -2*k*atanh3 z-k+q-2*k*z^7/(7*(1-z^2)) ≤ k*(-log (q/k))-k+q ∧
    k*(-log (q/k))-k+q ≤ -2*k*atanh3 z-k+q
  constructor
  · have he : k*(2*(atanh3 z+z^7/(7*(1-z^2)))) =
        2*k*atanh3 z+2*k*z^7/(7*(1-z^2)) := by ring
    change k*log (q/k) ≤ k*(2*(atanh3 z+z^7/(7*(1-z^2)))) at hU
    rw [he] at hU
    linarith only [hU]
  · linarith only [hL]

#print axioms poissonDev_rounded_right_bounds
#print axioms poissonDev_rounded_left_bounds
end AgrawalIV1
