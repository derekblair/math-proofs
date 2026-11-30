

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


namespace AgrawalIV1
open Real Set BinomialAngularKL
open scoped BigOperators

theorem selfMode_fit_eq_normal {n k : ℕ} {a p : ℝ} (hn : 0<n) (hk : k≤n)
    (hp : 0<p) (hp1 : p<1) :
    tiltFitTerm (n:ℝ) k (selfMode k (n-k)) a ((n:ℝ)*p) =
      normalBinomialTerm n p a k := by
  have hkn : k+(n-k)=n := Nat.add_sub_of_le hk
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hc : (k:ℝ)+((n-k:ℕ):ℝ)=(n:ℝ) := by exact_mod_cast hkn
  have hm := binomial_tilt p (1-a) k (n-k) hp hp1 (hkn.symm ▸ hn)
  dsimp only at hm
  rw [hc,show 1-(1-a)=a by ring] at hm
  unfold tiltFitTerm normalBinomialTerm countMass
  rw [countKL_eq_bernKL_formula hnR, show (n:ℝ)*p/(n:ℝ)=p by field_simp [hnR.ne']]
  have hs : binMass ((k:ℝ)/(n:ℝ)) k (n-k) = selfMode k (n-k) := by
    unfold binMass selfMode
    rw [hkn,show 1-(k:ℝ)/(n:ℝ)=((n-k:ℕ):ℝ)/(n:ℝ) by rw [Nat.cast_sub hk]; field_simp [hnR.ne']]
    <;> rfl
  rw [hs] at hm
  simpa only [bernKL,mul_assoc] using hm.symm

private theorem fitSlope_at_intensity {N k p : ℝ} (hN : 0<N) (hp : 0<p) (hp1 : p<1) :
    fitSlope N k (N*p) = (N*p-k)/(N*p*(1-p)) := by
  have he : N-N*p=N*(1-p) := by ring
  unfold fitSlope
  rw [he]
  field_simp [hN.ne',hp.ne',(sub_pos.mpr hp1).ne']
  ring

theorem selfMode_fit_score_cover {n : ℕ} {q l : ℝ} (hn : 0<n) (hl : 0<l) (hlq : l≤q)
    (hq : q≤(n:ℝ)/2) (S : Finset ℕ) (hS : S ⊆ Finset.range (n+1)) :
    (∑ k ∈ S, (fitSlope (n:ℝ) k q)^2*tiltFitTerm (n:ℝ) k (selfMode k (n-k)) 1 q) ≤ 2/l := by
  let N : ℝ := n
  let p : ℝ := q/N
  have hN : 0<N := by dsimp [N]; exact_mod_cast hn
  have hqp : N*p=q := by dsimp [p]; field_simp [hN.ne']
  have hp : 0<p := div_pos (hl.trans_le hlq) hN
  have hp₀ : p≤1/2 := (div_le_iff₀ hN).2 (by dsimp [N]; linarith)
  have hp1 : p<1 := by linarith
  have hsum := signed_excess_untilted_curvature hn hp hp1 S hS
  have hvl : l/2 ≤ N*p*(1-p) := by
    rw [hqp]
    nlinarith only [hlq,mul_nonneg (show 0≤q by linarith) (show 0≤1/2-p by linarith)]
  refine le_trans ?_ ((one_div_le_one_div_of_le (show 0<l/2 by positivity) hvl).trans_eq (by ring))
  refine le_trans (le_of_eq ?_) hsum
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k≤n := Nat.le_of_lt_succ (Finset.mem_range.1 (hS hk))
  have H := selfMode_fit_eq_normal (a:=1) hn hkn hp hp1
  change (fitSlope N (k:ℝ) q)^2*tiltFitTerm N k (selfMode k (n-k)) 1 q =
    countMass n p k * ((N*p-(k:ℝ))/(N*p*(1-p)))^2
  rw [← hqp]
  unfold N at H ⊢
  rw [H,fitSlope_at_intensity hN hp hp1]
  simp only [normalBinomialTerm,sub_self,zero_mul,exp_zero,mul_one]
  ring

#print axioms selfMode_fit_eq_normal
#print axioms selfMode_fit_score_cover
end AgrawalIV1
