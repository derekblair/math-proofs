import SharpKLGlobalSmallTilt
import SharpKLTinyScore

namespace SharpKL
open Real
open scoped BigOperators

theorem fitted_mass_half_pi {n k : ℕ} (hk : 0<k) (hkn : 2*k≤n) :
    fittedMass n k ≤ (1:ℝ)/(sqrt π*sqrt (k:ℝ)) := by
  let l := n-k
  have he : k+l=n := by dsimp [l]; omega
  have hl : 0<l := by dsimp [l]; omega
  have hnl : n≤2*l := by dsimp [l]; omega
  have hs := fitted_stirling_mul hk hl
  rw [he] at hs
  have hR : (n:ℝ)≤2*(l:ℝ) := by exact_mod_cast hnl
  have hL : (0:ℝ)<l := by exact_mod_cast hl
  have hK : (0:ℝ)<k := by exact_mod_cast hk
  have hs2 : sqrt (2*(k:ℝ))=sqrt 2*sqrt (k:ℝ) := Real.sqrt_mul (by norm_num) _
  have hr := Real.sqrt_le_sqrt (show 2*(n:ℝ) ≤ 2*(2*(l:ℝ)) by linarith only [hR])
  rw [Real.sqrt_mul (y:=2*(l:ℝ)) (by norm_num : (0:ℝ)≤2)] at hr
  apply (le_div_iff₀ (show 0<sqrt π*sqrt (k:ℝ) by positivity)).2
  apply le_of_mul_le_mul_right _ (show 0<sqrt 2*sqrt (2*(l:ℝ)) by positivity)
  calc
    _ = fittedMass n k*(sqrt (2*(k:ℝ))*sqrt (2*(l:ℝ)))*sqrt π := by rw [hs2]; ring
    _ ≤ _ := by simpa only [one_mul] using hs.trans hr

theorem sqrt_mul_kernel_peak {z : ℝ} (hz : 0≤z) :
    sqrt z * kernel z ≤ (3/2:ℝ)*sqrt (3/2)*exp (-(3/2)) := by
  let t : ℝ := 3/2
  have ht : 0≤t := by norm_num [t]
  have hp := kernel_peak (z/t)
  have hT : z/t*exp (-(z/t)) = kernel (z/t) := rfl
  have hs : z*exp (-(z/t)) ≤ t*exp (-1) := by
    calc
      _ = t*kernel (z/t) := by
        rw [←hT]
        dsimp [t]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp ht
  have hCube : (z*exp (-(z/t)))^3 ≤ (t*exp (-1))^3 :=
    pow_le_pow_left₀ (by positivity) hs _
  have hEq (x : ℝ) (hx : 0≤x) :
      (sqrt x*(x*exp (-x)))^2 = (x*exp (-(x/t)))^3 := by
    rw [mul_pow,sq_sqrt hx,mul_pow,mul_pow]
    have he : exp (-x)^2=exp (-(x/t))^3 := by
      rw [←Real.exp_nat_mul,←Real.exp_nat_mul]
      congr 1
      dsimp [t]
      push_cast
      ring
    rw [he]
    ring
  have hRt : t/t=1 := div_self (by norm_num [t])
  have hLeft : (sqrt z*kernel z)^2=(z*exp (-(z/t)))^3 := hEq z hz
  have hRight : (t*sqrt t*exp (-t))^2 = (t*exp (-1))^3 := by
    rw [show t*sqrt t*exp (-t) = sqrt t*(t*exp (-t)) by ring, hEq t ht,hRt]
  rw [←hLeft,←hRight] at hCube
  apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
  simpa only [pow_two] using hCube

#print axioms fitted_mass_half_pi
#print axioms sqrt_mul_kernel_peak
end SharpKL
