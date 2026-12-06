import SharpKLInwardMidpointMesh
import SharpKLInwardMidpointFar

namespace SharpKL
open Real Set MeasureTheory

theorem inward_midpoint_mesh_budget {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p≤1/4) (ha : 0≤a) (hq : (8/3)*a≤(n:ℝ)*p) :
    sqrt (2*(a*(n:ℝ))/π) * (1/(n:ℝ)) *
      ((sqrt (p*(1-p)))⁻¹*exp (-1))≤208/1000 := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hV : 0<p*(1-p) := mul_pos hp (by linarith only [hp'])
  have hE : (2718/1000:ℝ)≤exp 1 := by linarith only [exp_one_gt_d9]
  have hPi : (314/100:ℝ)≤π := by linarith only [Real.pi_gt_d2]
  have hA : (2:ℝ)*a≤(n:ℝ)*(p*(1-p)) := by
    have h₁ := mul_le_mul_of_nonneg_right (show (3/4:ℝ)≤1-p by linarith only [hp'])
      (show 0≤(n:ℝ)*p by positivity)
    linarith only [h₁, mul_le_mul_of_nonneg_left hq (show (0:ℝ)≤3/4 by norm_num)]
  let B : ℝ := (314/100)*(2718/1000)^2
  have hB : B≤π*(exp 1)^2 := by
    apply mul_le_mul hPi _ (by positivity) pi_pos.le
    exact pow_le_pow_left₀ (by norm_num) hE _
  have hBM : B*((2:ℝ)*a)≤(π*(exp 1)^2)*((n:ℝ)*(p*(1-p))) :=
    mul_le_mul hB hA (by positivity) (by positivity)
  have hEq : (sqrt (2*(a*(n:ℝ))/π) * (1/(n:ℝ)) *
      ((sqrt (p*(1-p)))⁻¹*exp (-1)))^2 =
      2*a/((π*(exp 1)^2)*((n:ℝ)*(p*(1-p)))) := by
    simp only [mul_pow,div_pow,inv_pow,one_pow,sq_sqrt (by positivity : 0≤2*(a*(n:ℝ))/π),
      sq_sqrt hV.le,exp_neg]
    field_simp [hnR.ne',hV.ne',pi_pos.ne',(exp_pos (1:ℝ)).ne']
  apply nonneg_le_nonneg_of_sq_le_sq (by norm_num)
  rw [←pow_two,←pow_two (208/1000:ℝ),hEq]
  apply (div_le_iff₀ (by positivity)).2
  have hConst : (2:ℝ) ≤ (208/1000)^2*(B*2) := by norm_num [B]
  have hL := mul_le_mul_of_nonneg_right hConst ha
  have hR := mul_le_mul_of_nonneg_left hBM (show (0:ℝ)≤(208/1000)^2 by norm_num)
  linarith only [hL,hR]

/-- Sharp inward derivative cap in the low-intensity high-tilt regime
    whenever the expected rare count is at least eight thirds of the tilt. -/
theorem inward_midpoint_sharp {n : ℕ} (hn : 1024≤n) {p a : ℝ}
    (hp : 0<p) (hp' : p≤1/4) (ha : 0≤a)
    (hσ : 64≤a*(n:ℝ)) (hq : (8/3)*a≤(n:ℝ)*p) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a)≤2/exp 1 := by
  have hn₀ : 0<n := by omega
  have hpH : p≤1/2 := by linarith only [hp']
  have hp₁ : p<1 := by linarith only [hp']
  have hb : 1/2≤1-p := by linarith only [hp']
  have hb₁ : 1-p<1 := by linarith only [hp]
  let T := inwardHalfTime p
  have hT : 0≤T := inwardHalfTime_nonneg hp hpH
  have hCut : clipProb (1-p) T=1/2 := clipProb_at_inwardHalfTime hp hp₁
  have hClip : inwardClipProb p T=1/2 := by
    unfold inwardClipProb
    rw [hCut]
    norm_num
  have hV : 0<p*(1-p) := mul_pos hp (by linarith only [hp'])
  have hVmin (r : ℝ) (hr : r∈Icc (clipProb (1-p) T) (1-p)) : p*(1-p)≤r*(1-r) := by
    apply variance_between_endpoints hr
    · rw [hCut]
      nlinarith only [sq_nonneg (p-1/2)]
    · ring_nf
      exact le_rfl
  have hF := inward_midpoint_far_counts_bound hn hp hp₁ ha
    (show (1/2:ℝ)∈Icc 0 1 from ⟨by norm_num,by norm_num⟩) hσ (inward_sharp_half_clip_rate hp hp')
  have hP := inward_reflected_midpoint_transfer hn₀ hb hb₁ ha hT hV hCut hVmin
  rw [near_continuum_subst (by linarith only [hb] : 0<1-p) hb₁ hT] at hP
  have hM := inward_midpoint_mesh_budget hn₀ hp hp' ha hq
  have hI := inward_logit_integral_to_half hp hpH
    (show 0≤a*(n:ℝ) by positivity)
  have hEq := inward_high_partition (a:=a) hn₀ hp hp₁ hT
  dsimp only at hEq
  rw [hEq,hCut,show (1:ℝ)-1/2=1/2 by norm_num]
  change 2*sqrt a*inwardFarMass n p a (1/2)+
    2*sqrt a*inwardReflectedNearMass n (1-p) a T≤_
  have hC : (735/1000:ℝ)<2/exp 1 := by
    apply (lt_div_iff₀ (exp_pos _)).2
    linarith only [exp_one_lt_d9]
  linarith only [hF,hP,hM,hI,hC]

#print axioms inward_midpoint_mesh_budget
#print axioms inward_midpoint_sharp
end SharpKL
