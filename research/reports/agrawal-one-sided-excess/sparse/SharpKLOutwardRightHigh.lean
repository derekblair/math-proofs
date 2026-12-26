import SharpKLOutwardRightBudget
import SharpKLOutwardNearRightCounts

namespace SharpKL
open Real Set MeasureTheory

/-- Sharp outward bound at all failure-scaled tilts τ≥64. No
independent lower bound on the expected failure count is needed. -/
theorem outward_right_high_tau_sharp {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p≤1/2) (ha : a∈Icc (0:ℝ) 1)
    (hτ : 64≤a*((n:ℝ)*p)) :
    2*a*sqrt a*deriv (signedMoment n (1-p)) (1-a) ≤ 2/exp 1 := by
  let H := (sqrt (clipVar p 1))⁻¹
  let R := sqrt (2*(a*(n:ℝ))/π)*(1/(n:ℝ))
  let σ := a*(n:ℝ)
  let c := clipProb p 1
  have hp₁ : p<1 := by linarith only [hp']
  have hq : 64≤(n:ℝ)*p := by
    have h := mul_le_mul_of_nonneg_right ha.2 (show 0≤(n:ℝ)*p by positivity)
    linarith only [h,hτ]
  have hE := outward_clip_kernel_budget hp hp' ha.1 hτ
  change kernel (σ*clipKL p 1)≤(1/100)*exp (-1) at hE
  have hJoin : nearDensity p σ c=H*kernel (σ*clipKL p 1) := by
    have hC : nearClamp p c=c := nearClamp_eq ⟨le_rfl,clipProb_le_mean hp hp₁ (by norm_num)⟩
    unfold nearDensity nearKernel nearWeight
    dsimp only [H,clipVar,clipKL]
    rw [hC]
    exact mul_comm _ _
  have hCt : nearDensity p σ c≤(1/100)*H*exp (-1) := by
    rw [hJoin]
    have h := mul_le_mul_of_nonneg_left hE (show 0≤H by dsimp [H]; positivity)
    linarith only [h]
  have hM := outward_right_mesh_budget hn hp hp' ha.1 ha.2 hq
  change R*(H*exp (-1))≤88/1000 at hM
  have hNear := outward_near_right_transfer hn hp hp' ha.1
  change 2*sqrt a*outwardNearMass n p a≤
    3/5+R*(H*exp (-1)+nearDensity p σ c) at hNear
  have hTop := mul_le_mul_of_nonneg_left hCt (show 0≤R by dsimp [R]; positivity)
  have hFar := outward_right_far_counts hn hp hp' ha.1 hq hτ
  rw [outward_failure_partition hn hp hp']
  have hCap : (732/1000:ℝ)<2/exp 1 := by
    apply (lt_div_iff₀ (exp_pos _)).2
    linarith only [exp_one_lt_d9]
  linarith only [hNear,hFar,hM,hTop,hCap]

#print axioms outward_right_high_tau_sharp
end SharpKL
