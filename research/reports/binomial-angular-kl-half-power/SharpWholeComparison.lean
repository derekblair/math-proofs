import BinomialWholeBound
import SharpAngularKernel

namespace BinomialAngularKL
open MeasureTheory Real Set
open scoped BigOperators

noncomputable def sharpCoefficient (a p : ℝ) : ℝ :=
  √(2*a/π) * ∫ t : ℝ, sharpAngularKernel a p t

private theorem weighted_mesh (n : ℕ) (hn : 0<n) :
    √(2*(n:ℝ)/π)*(2*angularMesh n)=√π := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h2 : 0 < √(2:ℝ) := by positivity
  have hsn : 0 < √(n:ℝ) := sqrt_pos.2 hn'
  have hsp : 0 < √π := sqrt_pos.2 pi_pos
  unfold angularMesh
  rw [sqrt_div (by positivity : 0≤2*(n:ℝ)),sqrt_mul (by norm_num : (0:ℝ)≤2)]
  field_simp [hsp.ne',hsn.ne',h2.ne']
  nlinarith [sq_sqrt pi_pos.le]

private theorem coefficient_scaling {n : ℕ} {a p : ℝ} (ha : 0<a) :
    √(2*(n:ℝ)/π) * (∫ t : ℝ, sharpAngularKernel (a*n) p t) =
      sharpCoefficient (a*n) p/√a := by
  have hs : 0 < √a := sqrt_pos.2 ha
  unfold sharpCoefficient
  have he : (2*(a*(n:ℝ))/π) = a*(2*(n:ℝ)/π) := by ring
  rw [he,sqrt_mul ha.le]
  field_simp [hs.ne']

private theorem sharp_interior {n : ℕ} (hn : 0<n) {p x : ℝ}
    (hp : 0<p) (hp1 : p<1) (hx : x<1) :
    ∑ k ∈ Finset.Ioo 0 n, tiltedTerm n p x k ≤
      √π+sharpCoefficient ((1-x)*(n:ℝ)) p/√(1-x) := by
  let A := √(2*(n:ℝ)/π)
  let a := (1-x)*(n:ℝ)
  let c := angularMesh n
  let b := angle p
  let K := sharpAngularKernel a p
  let val := fun k : ℕ => A*exp (-a*bernKL ((k:ℝ)/n) p)
  let f := fun t : ℝ => A*modeEnvelope K b c t
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ha : 0 < a := mul_pos (sub_pos.mpr hx) hn'
  have hc : 0 ≤ c := by dsimp [c,angularMesh]; positivity
  have hAn : 0 ≤ A := sqrt_nonneg _
  have hkInt : Integrable K := sharpAngularKernel_integrable hp hp1
  have hf : Integrable f := (integrable_modeEnvelope hkInt hc (m:=b)).const_mul A
  have hpw : ∀ k ∈ Finset.Ioo 0 n, tiltedTerm n p x k ≤ val k * volume.real (outwardCell n k) := by
    intro k hk
    obtain ⟨hk0,hkn⟩ := Finset.mem_Ioo.mp hk
    have hs : k+(n-k)=n := Nat.add_sub_of_le hkn.le
    have hc' : (1:ℝ)-(k:ℝ)/n = ((n-k:ℕ):ℝ)/n := by
      rw [Nat.cast_sub hkn.le]
      field_simp [hn'.ne']
    have hw : binMass ((k:ℝ)/n) k (n-k) ≤ A*volume.real (outwardCell n k) := by
      unfold binMass
      rw [hs,hc']
      exact outwardCell_weight hk0 hkn
    rw [tiltedTerm_eq hn hkn.le hp hp1]
    dsimp [val,a]
    have he : -(1-x)*(n:ℝ)*bernKL ((k:ℝ)/n) p =
        -((1-x)*(n:ℝ))*bernKL ((k:ℝ)/n) p := by ring
    rw [he]
    exact (mul_le_mul_of_nonneg_right hw (exp_nonneg _)).trans_eq (by ring)
  have hdom : ∀ k ∈ Finset.Ioo 0 n, ∀ t ∈ outwardCell n k, val k ≤ f t := by
    intro k hk t ht
    obtain ⟨hk0,hkn⟩ := Finset.mem_Ioo.mp hk
    have hq : 0≤(k:ℝ)/n := by positivity
    have hq1 : (k:ℝ)/n≤1 := (div_le_one hn').2 (by exact_mod_cast hkn.le)
    have hK : K (angularGrid n k) = exp (-a*bernKL ((k:ℝ)/n) p) := by
      dsimp [K,sharpAngularKernel,angularGrid]
      rw [indicator_of_mem mode_mem,angleProb_angle hq hq1]
    have hh := outwardCell_center_proximity hk0 hkn ht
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
  have hbnd := disjoint_cell_sum_le_integral volume (Finset.Ioo 0 n) (outwardCell n)
    Set.univ f val (tiltedTerm n p x) hf.integrableOn hf0
    (fun i _ => outwardCell_measurable n i)
    (fun i _ j _ hij => outwardCell_pairwise n hij)
    (fun _ _ => Set.subset_univ _)
    (fun i _ => outwardCell_finite n i) hpw hdom
  apply hbnd.trans_eq
  rw [setIntegral_univ]
  dsimp [f]
  rw [integral_const_mul,integral_modeEnvelope hkInt hc,show K b=1 from sharpAngularKernel_at_mode hp hp1,
    mul_one,mul_add]
  have hmesh := weighted_mesh n hn
  have hscale := coefficient_scaling (n:=n) (p:=p) (sub_pos.mpr hx)
  change A * (∫ t, K t)+A*(2*c)=_
  rw [show A*(2*c)=√π from hmesh, show A*(∫t,K t)=_ from hscale]
  ring

/-- Exact finite upper comparison against the actual two-sided variational
integral. No external numerical certificate is needed for this statement. -/
theorem binomial_sharp_comparison {n : ℕ} (hn : 0<n) {p x : ℝ}
    (hp : 0<p) (hp1 : p<1) (hx : x<1) :
    tiltedSum n p x ≤ 2+√π+sharpCoefficient ((1-x)*(n:ℝ)) p/√(1-x) := by
  have he : Finset.range (n+1) = insert n (insert 0 (Finset.Ioo 0 n)) := by
    ext k
    simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Ioo]
    omega
  unfold tiltedSum
  rw [he,Finset.sum_insert (by simp [hn.ne']),Finset.sum_insert (by simp)]
  linarith [endpoint_zero_le hn hp hp1 hx,endpoint_top_le hn hp hp1 hx,
    sharp_interior hn hp hp1 hx]

#print axioms binomial_sharp_comparison
end BinomialAngularKL
