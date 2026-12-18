import SharpKLOutwardNearIntegral
import SharpKLLeftMesh

namespace SharpKL
open Real Set

theorem nearClamp_mono (p : ℝ) : Monotone (nearClamp p) := by
  intro x y h
  exact min_le_min le_rfl (max_le_max le_rfl h)

private theorem nearClamp_before_clip {p r : ℝ} (hp : 0<p) (hp' : p<1)
    (hr : r≤clipProb p 1) : nearClamp p r=clipProb p 1 := by
  unfold nearClamp
  rw [max_eq_left hr,min_eq_right (clipProb_le_mean hp hp' (by norm_num))]

theorem nearWeight_antitone {p : ℝ} (hp : 0<p) (hp' : p≤1/2) :
    Antitone (nearWeight p) := by
  have hp1 : p<1 := by linarith only [hp']
  intro x y hxy
  let u := nearClamp p x
  let v := nearClamp p y
  have hu := nearClamp_mem hp hp1 x
  have hv := nearClamp_mem hp hp1 y
  have huv : u≤v := nearClamp_mono p hxy
  have hu0 : 0<u := (clipProb_pos hp hp1 1).trans_le hu.1
  have hu1 : u<1 := hu.2.trans_lt hp1
  have hsum : 0≤1-u-v := by dsimp [u,v]; linarith only [hu.2,hv.2,hp']
  have hprod : u*(1-u)≤v*(1-v) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr huv) hsum]
  change (sqrt (v*(1-v)))⁻¹≤(sqrt (u*(1-u)))⁻¹
  apply inv_anti₀ (sqrt_pos.mpr (mul_pos hu0 (sub_pos.mpr hu1)))
  exact sqrt_le_sqrt hprod

theorem nearWeight_bound {p : ℝ} (hp : 0<p) (hp' : p≤1/2) (x : ℝ) :
    nearWeight p x≤(sqrt (clipVar p 1))⁻¹ := by
  have hp1 : p<1 := by linarith only [hp']
  have hEq : nearWeight p (clipProb p 1)=(sqrt (clipVar p 1))⁻¹ := by
    unfold nearWeight clipVar
    rw [nearClamp_before_clip hp hp1 le_rfl]
  rcases le_total x (clipProb p 1) with h|h
  · unfold nearWeight clipVar
    rw [nearClamp_before_clip hp hp1 h]
  · exact (nearWeight_antitone hp hp' h).trans_eq hEq

theorem nearKernel_unimodal {p σ : ℝ} (hp : 0<p) (hp' : p<1) (hσ : 0≤σ) :
    ∃ c : ℝ, MonotoneOn (nearKernel p σ) (Iic c) ∧ AntitoneOn (nearKernel p σ) (Ici c) := by
  let r := clipProb p 1
  let z : ℝ → ℝ := fun x => σ*unitKL p (nearClamp p x)
  have hrp : r≤p := clipProb_le_mean hp hp' (by norm_num)
  have hzC : Continuous z := continuous_const.mul ((unitKL_continuous p).comp (nearClamp_continuous p))
  have hz : Antitone z := by
    intro x y hxy
    have hx := nearClamp_mem hp hp' x
    have hy := nearClamp_mem hp hp' y
    exact mul_le_mul_of_nonneg_left ((unitKL_antitone hp hp')
      ⟨(clipProb_pos hp hp' 1).le.trans hx.1,hx.2⟩
      ⟨(clipProb_pos hp hp' 1).le.trans hy.1,hy.2⟩ (nearClamp_mono p hxy)) hσ
  have hzp : z p=0 := by
    dsimp [z]
    rw [nearClamp_eq ⟨hrp,le_rfl⟩,unitKL_at_mean,mul_zero]
  by_cases hz1 : z r≤1
  · refine ⟨r,?_,?_⟩
    · intro x hx y hy _
      change kernel (z x)≤kernel (z y)
      dsimp [z]
      rw [nearClamp_before_clip hp hp' hx,nearClamp_before_clip hp hp' hy]
    · intro x hx y hy hxy
      exact kernel_mono ((hz hy).trans hz1) ((hz hx).trans hz1) (hz hxy)
  have hMem : (1:ℝ)∈Icc (z p) (z r) := by
    rw [hzp]
    exact ⟨by norm_num,le_of_not_ge hz1⟩
  obtain ⟨c,_,hc⟩ := intermediate_value_Icc' hrp hzC.continuousOn hMem
  refine ⟨c,?_,?_⟩
  · intro x hx y hy hxy
    exact kernel_anti (hc.ge.trans (hz hy)) (hc.ge.trans (hz hx)) (hz hxy)
  · intro x hx y hy hxy
    exact kernel_mono ((hz hy).trans hc.le) ((hz hx).trans hc.le) (hz hxy)

theorem nearDensity_drop_envelope {p σ : ℝ} (hp : 0<p) (hp' : p≤1/2) (hσ : 0≤σ) :
    ∃ V : ℝ → ℝ, Monotone V ∧
      (∀ x y : ℝ, x≤y → nearDensity p σ x-nearDensity p σ y≤V y-V x) ∧
      (∀ x, 0≤V x) ∧ (∀ x, V x≤2*(sqrt (clipVar p 1))⁻¹*exp (-1)) := by
  have hp1 : p<1 := by linarith only [hp']
  obtain ⟨c,hU,hD⟩ := nearKernel_unimodal hp hp1 hσ
  exact product_drop_envelope hU hD (nearWeight_antitone hp hp')
    (nearKernel_nonneg hp hp1 hσ) (fun _ => kernel_peak _) (nearWeight_nonneg p) (nearWeight_bound hp hp')

theorem near_scaled_mesh_budget {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p≤1/2) (ha : 0≤a) (ha' : a≤1) (hB : 512≤(n:ℝ)*p) :
    sqrt (2*(a*(n:ℝ))/π) * (1/(n:ℝ)) *
      (2*(sqrt (clipVar p 1))⁻¹*exp (-1))≤62/1000 := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hp1 : p<1 := by linarith only [hp']
  have hV := clipVar_pos hp hp1 1
  have hlo := clipVar_exp_lower hp hp' (t:=1) (by norm_num)
  have hExp : (2718/1000:ℝ)≤exp 1 := by linarith only [exp_one_gt_d9]
  have hPi : (3:ℝ)≤π := pi_gt_three.le
  have hSquare : (sqrt (2*(a*(n:ℝ))/π)*(1/(n:ℝ))*
      (2*(sqrt (clipVar p 1))⁻¹*exp (-1)))^2 ≤
      (16:ℝ)/(3*(2718/1000)*512) := by
    simp only [mul_pow,div_pow,inv_pow,one_pow,sq_sqrt (by positivity : 0≤2*(a*(n:ℝ))/π),
      sq_sqrt hV.le]
    have hDen : (3:ℝ)*(2718/1000)*512≤π*exp 1*((n:ℝ)*p) := by
      apply mul_le_mul _ hB (by norm_num) (by positivity)
      exact mul_le_mul hPi hExp (by norm_num) pi_pos.le
    have hInv : (clipVar p 1)⁻¹ ≤ 2*exp 1/p := by
      have h := inv_anti₀ (show 0<(p/2)*exp (-1) by positivity) hlo
      apply h.trans_eq
      rw [exp_neg]
      field_simp [hp.ne',(exp_pos (1:ℝ)).ne']
    have heq : (2*(a*(n:ℝ))/π)*(1/(n:ℝ)^2)*
        ((2:ℝ)^2*(2*exp 1/p)*exp (-1)^2) = 16*a/(π*exp 1*((n:ℝ)*p)) := by
      rw [exp_neg]
      field_simp [hnR.ne',hp.ne',pi_pos.ne',(exp_pos (1:ℝ)).ne']
      ring
    calc
      _ ≤ (2*(a*(n:ℝ))/π)*(1/(n:ℝ)^2)*
        ((2:ℝ)^2*(2*exp 1/p)*exp (-1)^2) := by
        gcongr
      _ = _ := heq
      _ ≤ 16/(3*(2718/1000)*512) :=
        div_le_div₀ (show (0:ℝ)≤16 by norm_num)
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ha' (show (0:ℝ)≤16 by norm_num))
          (by norm_num) hDen
  apply nonneg_le_nonneg_of_sq_le_sq (by norm_num)
  rw [←pow_two,←pow_two (62/1000:ℝ)]
  exact hSquare.trans (by norm_num)

#print axioms nearDensity_drop_envelope
#print axioms near_scaled_mesh_budget
end SharpKL
