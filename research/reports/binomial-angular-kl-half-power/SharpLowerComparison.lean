import BinomialOneSided
import SharpWholeComparison
import PoissonClamp

namespace BinomialAngularKL
open MeasureTheory Real Set
open scoped BigOperators

noncomputable def poissonCoefficient (a b : ℝ) : ℝ :=
  √(2*a/π) * ∫ t in (0:ℝ)..b, exp (-a*poissonAngle t b)

private theorem poisson_coefficient_scale {n : ℕ} {a b : ℝ} (ha : 0<a) :
    √(2*(n:ℝ)/π)*(∫ t in (0:ℝ)..b, exp (-(a*n)*poissonAngle t b)) =
      poissonCoefficient (a*n) b/√a := by
  have hs : 0 < √a := sqrt_pos.2 ha
  unfold poissonCoefficient
  rw [show (2*(a*(n:ℝ))/π) = a*(2*(n:ℝ)/π) by ring,sqrt_mul ha.le]
  field_simp [hs.ne']

private theorem sharp_lower_interior {n : ℕ} (hn : 0<n) {p x : ℝ}
    (hp : 0<p) (hp1 : p<1) (hx : x<1) :
    ∑ k ∈ (Finset.Ioo 0 n).filter (fun k : ℕ => (k:ℝ)<p*n), tiltedTerm n p x k ≤
      √π+poissonCoefficient ((1-x)*(n:ℝ)) (angle p)/√(1-x) := by
  let inds := (Finset.Ioo 0 n).filter fun k : ℕ => (k:ℝ)<p*n
  let A := √(2*(n:ℝ)/π)
  let a := (1-x)*(n:ℝ)
  let c := angularMesh n
  let b := angle p
  let K := fun y => exp (-a*poissonAngle y b)
  let env := fun t => K (min (t+c) b)
  let f := fun t => A*env t
  let S := Icc (0:ℝ) (b+c)
  let val := fun k : ℕ => A*exp (-a*bernKL ((k:ℝ)/n) p)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ha : 0 < a := mul_pos (sub_pos.mpr hx) hn'
  have hc : 0 ≤ c := by dsimp [c,angularMesh]; positivity
  have hb : 0 < b := by
    dsimp [b,angle]
    exact arcsin_pos.2 (sqrt_pos.2 hp)
  have hAn : 0 ≤ A := sqrt_nonneg _
  have hkc : ContinuousOn K (Icc 0 b) := by
    exact continuous_exp.comp_continuousOn (continuousOn_const.mul (poissonAngle_continuous_left hb).continuousOn)
  have hKm : MonotoneOn K (Icc 0 b) := by
    intro s hs t ht hst
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (poissonAngle_antitone_left hb hs ht hst) (neg_nonpos.mpr ha.le))
  have hKmax : K b=1 := by
    dsimp [K,poissonAngle]
    rw [div_self (by positivity : b^2≠0),log_one,mul_zero,zero_sub,neg_add_cancel,mul_zero,exp_zero]
  have henv : ContinuousOn env S := by
    apply hkc.comp (by fun_prop)
    intro s hs
    exact ⟨le_min (add_nonneg hs.1 hc) hb.le,min_le_right _ _⟩
  have hf : IntegrableOn f S := (henv.integrableOn_compact isCompact_Icc).const_mul A
  have hpw : ∀ k ∈ inds, tiltedTerm n p x k ≤ val k * volume.real (outwardCell n k) := by
    intro k hk
    obtain ⟨hk0,hkn⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp hk).1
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
  have hpair : ∀ k ∈ inds, ∀ t ∈ outwardCell n k, t∈S ∧ val k ≤ f t := by
    intro k hk t ht
    obtain ⟨hm,hk'⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk0,hkn⟩ := Finset.mem_Ioo.mp hm
    have hq : 0<(k:ℝ)/n := div_pos (by exact_mod_cast hk0) hn'
    have hqp : (k:ℝ)/n ≤ p := (div_le_iff₀ hn').2 hk'.le
    have hy : angularGrid n k ≤ b := angle_mono hqp
    obtain ⟨hlo,hhi⟩ := abs_le.1 (outwardCell_center_proximity hk0 hkn ht)
    have ht0 : 0≤t := (outwardCell_subset n k ht).1
    have hmGeom : angularGrid n k ≤ min (t+c) b := le_min (by linarith) hy
    have hD := bernKL_ge_poissonAngle hq hqp hp1
    have hK := hKm (show angularGrid n k ∈ Icc 0 b from ⟨angularGrid_nonneg n k,hy⟩)
      (show min (t+c) b ∈ Icc 0 b from ⟨le_min (add_nonneg ht0 hc) hb.le,min_le_right _ _⟩) hmGeom
    have had : exp (-a*bernKL ((k:ℝ)/n) p) ≤ K (angularGrid n k) :=
      exp_le_exp.mpr (mul_le_mul_of_nonpos_left hD (neg_nonpos.mpr ha.le))
    refine ⟨⟨ht0,by linarith⟩,mul_le_mul_of_nonneg_left (had.trans hK) hAn⟩
  have hS : 0≤b+c := add_nonneg hb.le hc
  have hbnd := disjoint_cell_sum_le_integral volume inds (outwardCell n)
    S f val (tiltedTerm n p x) hf
    (fun _ => mul_nonneg hAn (exp_nonneg _))
    (fun i _ => outwardCell_measurable n i)
    (fun i _ j _ hij => outwardCell_pairwise n hij)
    (fun k hk t ht => (hpair k hk t ht).1)
    (fun i _ => outwardCell_finite n i) hpw (fun k hk t ht => (hpair k hk t ht).2)
  refine hbnd.trans ?_
  dsimp [f,S]
  rw [integral_const_mul,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hS]
  have hi := integral_clamp_shift_le hb.le hc hkc (fun _ _ => exp_nonneg _) hKmax
  calc
    _ ≤ A*((∫ t in (0:ℝ)..b,K t)+2*c) := mul_le_mul_of_nonneg_left hi hAn
    _ = _ := by
      rw [mul_add,show A*(2*c)=√π from weighted_mesh n hn,
        show A*(∫ t in (0:ℝ)..b,K t)=_ from poisson_coefficient_scale (n:=n) (b:=b) (sub_pos.mpr hx)]
      ring

/-- Finite rigorous comparison to the actual one-sided Poisson integral. -/
theorem binomial_sharp_lower_comparison {n : ℕ} (hn : 0<n) {p x : ℝ}
    (hp : 0<p) (hp1 : p<1) (hx : x<1) :
    lowerMoment n p x ≤ 2+√π+poissonCoefficient ((1-x)*(n:ℝ)) (angle p)/√(1-x) := by
  classical
  have hb :
      ∑ k ∈ Finset.range (n+1) \ lowerIndices n p, binMass p k (n-k) ≤ 1 := by
    rw [← binomial_normalized n p]
    apply Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
    intro i _ _
    unfold binMass
    positivity
  unfold lowerMoment
  rw [lower_partition hn hp hp1,Finset.sum_insert (by simp)]
  rw [lower_partition hn hp hp1] at hb
  linarith [endpoint_zero_le hn hp hp1 hx,sharp_lower_interior hn hp hp1 hx]

noncomputable def dimensionlessPoissonL (r : ℝ) : ℝ :=
  √(2/π) * ∫ u in (0:ℝ)..r, exp (-(poissonAngle u r))

theorem poissonCoefficient_eq_dimensionless {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    poissonCoefficient a b = dimensionlessPoissonL (√a*b) := by
  let s := √a
  have hs : 0 < s := sqrt_pos.2 ha
  have hsq : s^2=a := sq_sqrt ha.le
  let g := fun u => exp (-(poissonAngle u (s*b)))
  have hK : (fun t => exp (-a*poissonAngle t b)) = fun t => g (s*t) := by
    funext t
    dsimp [g]
    rw [poissonAngle_scale hs.ne' hb.ne',hsq]
    ring_nf
  unfold poissonCoefficient dimensionlessPoissonL
  rw [hK,intervalIntegral.integral_comp_mul_left (f:=g) hs.ne',mul_zero,smul_eq_mul]
  have hcoef : √(2*a/π)=√(2/π)*s := by
    rw [show 2*a/π=(2/π)*a by ring,sqrt_mul (by positivity : 0≤2/π)]
  rw [hcoef]
  field_simp [hs.ne']
  dsimp [g,s]
  rw [mul_comm (√a) b]

#print axioms binomial_sharp_lower_comparison
#print axioms poissonCoefficient_eq_dimensionless
end BinomialAngularKL
