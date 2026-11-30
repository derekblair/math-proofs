namespace BinomialAngularKL
open MeasureTheory Real Set AgrawalIV1
open scoped BigOperators

private theorem centered_prefactor {n q : ℝ} (hn : 0 < n) (hq : 0 < q) (hQ : q < 1) :
    1 / √(2 * π * n * q * (1-q)) = √(2*n/π) * ((1/(2*n)) * (√(q*(1-q)))⁻¹) := by
  have hp := Real.pi_pos
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, div_pow, div_pow, inv_pow, mul_pow (2:ℝ)]
  simp only [one_pow, sq_sqrt (by positivity : 0 ≤ 2*π*n*q*(1-q)),
    sq_sqrt (by positivity : 0 ≤ 2*n/π), sq_sqrt (by positivity : 0 ≤ q*(1-q))]
  field_simp

theorem centeredCell_stirling_weight {n k : ℕ} (hk : 0<k) (hkn : k<n) :
    (n.choose k : ℝ) * ((k:ℝ)/n)^k * (((n-k:ℕ):ℝ)/n)^(n-k) ≤
      √(2*(n:ℝ)/π) * volume.real (centeredCell n k) := by
  have hs : k+(n-k)=n := Nat.add_sub_of_le hkn.le
  have hn : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hq : 0 < (k:ℝ)/n := div_pos (by exact_mod_cast hk) hn
  have hQ : (k:ℝ)/n < 1 := (div_lt_one hn).2 (by exact_mod_cast hkn)
  have hc : ((n-k:ℕ):ℝ)/n = 1-(k:ℝ)/n := by
    rw [Nat.cast_sub hkn.le]
    field_simp
  have H := binomial_self_mode_le k (n-k) hk (by omega)
  rw [hs] at H
  rw [hc,centered_prefactor hn hq hQ] at H
  rw [hc]
  exact H.trans (mul_le_mul_of_nonneg_left (centeredCell_weight_density hk hkn) (sqrt_nonneg _))

private theorem centered_coefficient_scaling {n : ℕ} {a p : ℝ} (ha : 0<a) :
    √(2*(n:ℝ)/π) * (∫ t : ℝ, sharpAngularKernel (a*n) p t) =
      sharpCoefficient (a*n) p/√a := by
  have hs : 0 < √a := sqrt_pos.2 ha
  unfold sharpCoefficient
  have he : (2*(a*(n:ℝ))/π) = a*(2*(n:ℝ)/π) := by ring
  rw [he,sqrt_mul ha.le]
  field_simp [hs.ne']

theorem centered_sharp_interior {n : ℕ} (hn2 : 2≤n) {p x : ℝ}
    (hp : 0<p) (hp1 : p<1) (hx : x<1) :
    ∑ k ∈ Finset.Ioo 0 n, tiltedTerm n p x k ≤
      angularMeshError (n:ℝ)+sharpCoefficient ((1-x)*(n:ℝ)) p/√(1-x) := by
  have hn : 0<n := by omega
  let A := √(2*(n:ℝ)/π)
  let a := (1-x)*(n:ℝ)
  let c := centeredRadius n
  let b := angle p
  let K := sharpAngularKernel a p
  let val := fun k : ℕ => A*exp (-a*bernKL ((k:ℝ)/n) p)
  let f := fun t : ℝ => A*modeEnvelope K b c t
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ha : 0 < a := mul_pos (sub_pos.mpr hx) hn'
  have hc : 0 ≤ c := centeredRadius_nonneg n
  have hAn : 0 ≤ A := sqrt_nonneg _
  have hkInt : Integrable K := sharpAngularKernel_integrable hp hp1
  have hf : Integrable f := (integrable_modeEnvelope hkInt hc (m:=b)).const_mul A
  have hpw : ∀ k ∈ Finset.Ioo 0 n, tiltedTerm n p x k ≤ val k * volume.real (centeredCell n k) := by
    intro k hk
    obtain ⟨hk0,hkn⟩ := Finset.mem_Ioo.mp hk
    have hs : k+(n-k)=n := Nat.add_sub_of_le hkn.le
    have hc' : (1:ℝ)-(k:ℝ)/n = ((n-k:ℕ):ℝ)/n := by
      rw [Nat.cast_sub hkn.le]
      field_simp [hn'.ne']
    have hw : binMass ((k:ℝ)/n) k (n-k) ≤ A*volume.real (centeredCell n k) := by
      unfold binMass
      rw [hs,hc']
      exact centeredCell_stirling_weight hk0 hkn
    rw [tiltedTerm_eq hn hkn.le hp hp1]
    dsimp [val,a]
    have he : -(1-x)*(n:ℝ)*bernKL ((k:ℝ)/n) p =
        -((1-x)*(n:ℝ))*bernKL ((k:ℝ)/n) p := by ring
    rw [he]
    exact (mul_le_mul_of_nonneg_right hw (exp_nonneg _)).trans_eq (by ring)
  have hdom : ∀ k ∈ Finset.Ioo 0 n, ∀ t ∈ centeredCell n k, val k ≤ f t := by
    intro k hk t ht
    obtain ⟨hk0,hkn⟩ := Finset.mem_Ioo.mp hk
    have hq : 0≤(k:ℝ)/n := by positivity
    have hq1 : (k:ℝ)/n≤1 := (div_le_one hn').2 (by exact_mod_cast hkn.le)
    have hK : K (angularGrid n k) = exp (-a*bernKL ((k:ℝ)/n) p) := by
      dsimp [K,sharpAngularKernel,angularGrid]
      rw [indicator_of_mem mode_mem,angleProb_angle hq hq1]
    have hh : |t-angularGrid n k| ≤ c := centeredCell_proximity hk0 hkn ht
    rw [abs_sub_comm] at hh
    have h := le_modeEnvelope (sharpAngularKernel_lhs ha.le hp hp1)
      (sharpAngularKernel_rhs ha.le hp hp1) hh
    change K (angularGrid n k) ≤ modeEnvelope K b c t at h
    rw [hK] at h
    exact mul_le_mul_of_nonneg_left h hAn
  have hf0 : ∀ t, 0≤f t := by
    intro t
    apply mul_nonneg hAn
    unfold modeEnvelope
    split_ifs <;> exact sharpAngularKernel_nonneg a p _
  have hbnd := disjoint_cell_sum_le_integral volume (Finset.Ioo 0 n) (centeredCell n)
    Set.univ f val (tiltedTerm n p x) hf.integrableOn hf0
    (fun _ _ => measurableSet_Ioc)
    (fun i _ j _ hij => centeredCell_pairwise n hij)
    (fun _ _ => Set.subset_univ _)
    (fun _ _ => measure_Ioc_lt_top.ne) hpw hdom
  apply hbnd.trans_eq
  rw [setIntegral_univ]
  dsimp [f]
  rw [MeasureTheory.integral_const_mul,integral_modeEnvelope hkInt hc,show K b=1 from sharpAngularKernel_at_mode hp hp1,
    mul_one,mul_add]
  have hmesh := centeredRadius_mesh hn2
  have hscale := centered_coefficient_scaling (n:=n) (p:=p) (sub_pos.mpr hx)
  change A * (∫ t, K t)+A*(2*c)=_
  rw [show A*(2*c)=angularMeshError (n:ℝ) from hmesh, show A*(∫t,K t)=_ from hscale]
  ring

theorem centered_endpoint_zero {n : ℕ} (hn : 0<n) {p x : ℝ} (hp : 0<p) (hp1 : p<1) :
    tiltedTerm n p x 0 = (1-p)^((1-x)*(n:ℝ)) := by
  rw [tiltedTerm_eq hn (Nat.zero_le n) hp hp1]
  have hkl : bernKL 0 p = -log (1-p) := by
    unfold bernKL
    simp only [zero_div,zero_mul,sub_zero,one_mul,zero_add]
    rw [log_div one_ne_zero (sub_ne_zero.mpr hp1.ne'),log_one,zero_sub]
  simp only [Nat.cast_zero,zero_div,Nat.sub_zero,hkl,show binMass 0 0 n=1 by simp [binMass],one_mul]
  rw [rpow_def_of_pos (sub_pos.2 hp1)]
  congr 1
  ring

theorem centered_endpoint_top {n : ℕ} (hn : 0<n) {p x : ℝ} (hp : 0<p) (hp1 : p<1) :
    tiltedTerm n p x n = p^((1-x)*(n:ℝ)) := by
  rw [tiltedTerm_eq hn le_rfl hp hp1]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hkl : bernKL 1 p = -log p := by
    unfold bernKL
    simp only [one_mul,sub_self,zero_div,zero_mul,add_zero]
    rw [log_div one_ne_zero hp.ne',log_one,zero_sub]
  rw [div_self hn'.ne',hkl,Nat.sub_self,show binMass 1 n 0=1 by simp [binMass],one_mul,rpow_def_of_pos hp]
  congr 1
  ring

/-- Exact finite comparison, retaining both endpoint masses and the centered radius. -/
theorem centered_sharp_comparison {n : ℕ} (hn2 : 2≤n) {p x : ℝ}
    (hp : 0<p) (hp1 : p<1) (hx : x<1) :
    tiltedSum n p x ≤ p^((1-x)*(n:ℝ))+(1-p)^((1-x)*(n:ℝ))+
      angularMeshError (n:ℝ)+sharpCoefficient ((1-x)*(n:ℝ)) p/√(1-x) := by
  have hn : 0<n := by omega
  have he : Finset.range (n+1) = insert n (insert 0 (Finset.Ioo 0 n)) := by
    ext k
    simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Ioo]
    omega
  unfold tiltedSum
  rw [he,Finset.sum_insert (by simp [hn.ne']),Finset.sum_insert (by simp),
    centered_endpoint_zero hn hp hp1,centered_endpoint_top hn hp hp1]
  linarith only [centered_sharp_interior hn2 hp hp1 hx]

#print axioms centered_sharp_comparison
end BinomialAngularKL
