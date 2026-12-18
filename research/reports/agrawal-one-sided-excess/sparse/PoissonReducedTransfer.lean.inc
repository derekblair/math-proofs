
namespace AgrawalIV1
open Real BinomialAngularKL
open scoped BigOperators

theorem poissonDev_tail_ge_seventh {k q : ℝ} (hq : 0 < q) (h : q ≤ 13*k/25) :
    k/7 ≤ poissonDev k q := by
  have hk : 0 < k := by linarith
  have H := poissonDev_fit_mono_below hq h (show (13*k/25)≤k by linarith)
  apply le_trans _ H
  unfold poissonDev
  rw [show k/((13*k/25))=(25:ℝ)/13 by field_simp [hk.ne']]
  have hlog : (12:ℝ)/19 ≤ log (25/13) := by
    have ht := (atanh3_bounds (q:=6/19) (by norm_num) (by norm_num)).1
    have HH : log (1+6/19:ℝ)-log (1-6/19:ℝ)=log (25/13) := by
      rw [←log_div (by norm_num) (by norm_num)]
      norm_num
    rw [HH] at ht
    norm_num [atanh3] at ht
    linarith
  have hpos := mul_le_mul_of_nonneg_left hlog hk.le
  linarith only [hpos,hk]

theorem binomial_poisson_factor_655360_cut32768 {n : ℕ} (hn : 655360 ≤ n) :
    ((n:ℝ)/((n:ℝ)-32768))*sqrt ((n:ℝ)/((n:ℝ)-32768)) ≤ 35/32 := by
  have hN : (655360:ℝ) ≤ n := by exact_mod_cast hn
  let c : ℝ := (n:ℝ)/((n:ℝ)-32768)
  have hc : c ≤ 20/19 := (div_le_iff₀ (by linarith : 0<(n:ℝ)-32768)).2 (by linarith)
  have hS : sqrt c ≤ 33/32 :=
    (Real.sqrt_le_left (by norm_num)).2 (by linarith)
  exact (mul_le_mul hc hS (sqrt_nonneg _) (by norm_num)).trans (by norm_num)

theorem signed_tail_budget_cut32768 {a : ℝ} (ha : (1:ℝ)/169 ≤ a) :
    (1/a)*exp (-a*((32768:ℝ)/7)) ≤ 1/(2:ℝ)^19 := by
  have h0 : 0<a := by linarith
  have hA : 1/a ≤ 169 := (div_le_iff₀ h0).2 (by linarith)
  have hD : 27 ≤ a*((32768:ℝ)/7) := by linarith
  have he := exp_le_exp.mpr (neg_le_neg hD)
  have hBase : (2:ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hBase 27
  have heq : (exp 1)^27=exp (27:ℝ) := by rw [←Real.exp_nat_mul]; norm_num
  rw [heq] at hpow
  have hExp : exp (-27:ℝ) ≤ 1/(2:ℝ)^27 := by
    rw [Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by positivity) hpow
  have hb : (169:ℝ)*(1/(2:ℝ)^27) ≤ 1/(2:ℝ)^19 := by norm_num
  simpa only [neg_mul] using (mul_le_mul hA (he.trans hExp) (exp_nonneg _) (by norm_num : (0:ℝ) ≤ 169)).trans hb


theorem signed_binomial_large_from_poisson_cut32768 {n : ℕ} {p a T : ℝ}
    (hn : 655360 ≤ n) (hp : 0<p) (hp1 : p<1) (hq : (n:ℝ)*p ≤ 16816)
    (ha : 1/169 ≤ a) (ha1 : a ≤ 1) (hT : 1/16 ≤ T)
    (S : Finset ℕ) (hS : S ⊆ Finset.range (n+1))
    (hSign : (∀ k ∈ S, (n:ℝ)*p ≤ (k:ℝ)) ∨ (∀ k ∈ S, (k:ℝ) ≤ (n:ℝ)*p))
    (hPoisson : (∑ k ∈ S.filter (fun k => k ≤ 32768),poissonSignedWeight ((n:ℝ)*p) a k) ≤ (9/10)*T) :
    (∑ k ∈ S, (normalBinomialTerm n p a k-countMass n p k)) ≤ T := by
  classical
  let q : ℝ := (n:ℝ)*p
  let c : ℝ := (n:ℝ)/((n:ℝ)-32768)
  let A := S.filter (fun k => k ≤ 32768)
  let B := S.filter (fun k => ¬ k ≤ 32768)
  let f (k : ℕ) := normalBinomialTerm n p a k-countMass n p k
  have hn0 : 0<n := by omega
  have hN : (655360:ℝ) ≤ n := by exact_mod_cast hn
  have hc0 : 0 ≤ c := by dsimp [c]; exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hc : 0 ≤ c*sqrt c := mul_nonneg hc0 (sqrt_nonneg _)
  have hQ : 0<q := mul_pos (by exact_mod_cast hn0) hp
  have ha0 : 0<a := by linarith
  have hTop : (∑ k ∈ A,f k) ≤ (63/64)*T := by
    have hpt (k : ℕ) (hk : k ∈ A) : f k ≤ (c*sqrt c)*poissonSignedWeight q a k := by
      obtain ⟨hkS,hkM⟩ := Finset.mem_filter.1 hk
      have hkN := Nat.le_of_lt_succ (Finset.mem_range.1 (hS hkS))
      have hkR : (k:ℝ) ≤ 32768 := by exact_mod_cast hkM
      have H := binomial_signed_poisson_term_transfer (n:=n) (k:=k) (M:=32768) (a:=a)
        hQ (hq.trans (by norm_num)) hkR (by linarith) ha0.le ha1
      have hF := selfMode_fit_eq_normal (a:=a) hn0 hkN hp hp1
      have hF1 := selfMode_fit_eq_normal (a:=1) hn0 hkN hp hp1
      simp only [normalBinomialTerm,sub_self,zero_mul,exp_zero,mul_one] at hF1
      rw [hF,hF1] at H
      exact H
    have hsum := Finset.sum_le_sum hpt
    rw [←Finset.mul_sum] at hsum
    refine hsum.trans ((mul_le_mul_of_nonneg_left hPoisson hc).trans ?_)
    have H := mul_le_mul_of_nonneg_right (binomial_poisson_factor_655360_cut32768 hn)
      (show 0 ≤ (9/10:ℝ)*T by linarith)
    convert H using 1 <;> ring
  have hTail : (∑ k ∈ B,f k) ≤ 1/(2:ℝ)^19 := by
    let L : ℝ := 32768/7
    have hIncl : B ⊆ S.filter (fun k : ℕ => L ≤ (n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p) := by
      intro k hk
      obtain ⟨hkS,hgt⟩ := Finset.mem_filter.1 hk
      have hRK : (32768:ℝ) ≤ k := by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge hgt))
      have hkN := Nat.le_of_lt_succ (Finset.mem_range.1 (hS hkS))
      have hkR : (k:ℝ) ≤ n := by exact_mod_cast hkN
      have hP : (k:ℝ)/7 ≤ poissonDev (k:ℝ) q := poissonDev_tail_ge_seventh hQ (by dsimp [q]; linarith only [hRK,hq])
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
    exact H.trans (signed_tail_budget_cut32768 ha)
  have hsplit : (∑ k ∈ A,f k)+(∑ k ∈ B,f k)=∑ k ∈ S,f k :=
    Finset.sum_filter_add_sum_filter_not S (fun k => k ≤ 32768) f
  have H := add_le_add hTop hTail
  rw [hsplit] at H
  dsimp only [f] at H
  have hmargin : 1/(2:ℝ)^19 ≤ T/64 := (by norm_num : (1:ℝ)/(2:ℝ)^19 ≤ (1/16:ℝ)/64).trans
    (div_le_div_of_nonneg_right hT (by norm_num))
  have htarget : (63/64:ℝ)*T+1/(2:ℝ)^19 ≤ T := calc
    _ ≤ (63/64:ℝ)*T+T/64 := add_le_add le_rfl hmargin
    _ = T := by ring
  exact H.trans htarget

#print axioms poissonDev_tail_ge_seventh
#print axioms binomial_poisson_factor_655360_cut32768
#print axioms signed_tail_budget_cut32768
#print axioms signed_binomial_large_from_poisson_cut32768
end AgrawalIV1
