import SharpKLStirlingMode
import SharpKLContinuumKernel
import SharpKLMeshGlobal

namespace SharpKL
open Real

noncomputable def jacWeight (ρ y : ℝ) : ℝ := (sqrt (1-ρ*y))⁻¹

/-- Interior fitted-mass estimate in an arbitrary mesh scale B. Taking
B=n/2 gives the two half meshes; B=np gives the outward rare-count mesh. -/
theorem fitted_mass_stirling_scaled {n k : ℕ} (hk : 0<k) (hkn : k<n)
    {a B : ℝ} (ha : 0≤a) (hB : 0<B) :
    2*sqrt a*fittedMass n k ≤
      sqrt (2*a*B/π) * ((1/B)/sqrt ((k:ℝ)/B) * jacWeight (B/(n:ℝ)) ((k:ℝ)/B)) := by
  let l : ℕ := n-k
  have hl : 0<l := by dsimp [l]; omega
  have hn : 0<n := hk.trans hkn
  have he : k+l=n := by dsimp [l]; omega
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  have hlR : (0:ℝ)<l := by exact_mod_cast hl
  have hlSum : (l:ℝ)+(k:ℝ)=(n:ℝ) := by exact_mod_cast (show l+k=n by omega)
  have hv : 1-(B/(n:ℝ))*((k:ℝ)/B)=(l:ℝ)/(n:ℝ) := by
    field_simp [hnR.ne',hB.ne']
    linarith only [hlSum]
  let P : ℝ := (sqrt (2*(k:ℝ))*sqrt (2*(l:ℝ)))*sqrt π
  let R : ℝ := sqrt (2*a*B/π)*((1/B)/sqrt ((k:ℝ)/B)*((sqrt ((l:ℝ)/(n:ℝ)))⁻¹))
  have hP : 0<P := by dsimp [P]; positivity
  have hst0 := fitted_stirling_mul hk hl
  rw [he] at hst0
  have hst : fittedMass n k*P≤sqrt (2*(n:ℝ)) := by
    dsimp [P]
    rw [←mul_assoc]
    exact hst0
  have hId : R*P=2*sqrt a*sqrt (2*(n:ℝ)) := by
    apply (sq_eq_sq₀ (show 0≤R*P by dsimp [R]; positivity) (by positivity)).mp
    dsimp [R,P]
    simp only [mul_pow,div_pow,inv_pow,one_pow,
      sq_sqrt (show 0≤2*a*B/π by positivity),
      sq_sqrt (show 0≤(k:ℝ)/B by positivity),
      sq_sqrt (show 0≤(l:ℝ)/(n:ℝ) by positivity),
      sq_sqrt (show 0≤2*(k:ℝ) by positivity),
      sq_sqrt (show 0≤2*(l:ℝ) by positivity),
      sq_sqrt (show 0≤2*(n:ℝ) by positivity),sq_sqrt ha,sq_sqrt Real.pi_pos.le]
    field_simp [hB.ne',hnR.ne',hkR.ne',hlR.ne',Real.pi_pos.ne']
  change 2*sqrt a*fittedMass n k≤ _
  unfold jacWeight
  rw [hv]
  change 2*sqrt a*fittedMass n k≤R
  apply le_of_mul_le_mul_right _ hP
  calc
    _ = (2*sqrt a)*(fittedMass n k*P) := by ring
    _ ≤ 2*sqrt a*sqrt (2*(n:ℝ)) := mul_le_mul_of_nonneg_left hst (by positivity)
    _ = R*P := hId.symm

theorem jacWeight_nonneg (ρ y : ℝ) : 0≤jacWeight ρ y := by unfold jacWeight; positivity

theorem jacWeight_zero (ρ : ℝ) : jacWeight ρ 0=1 := by simp [jacWeight]

theorem jacWeight_continuousOn {ρ : ℝ} (hρ0 : 0≤ρ) (hρ1 : ρ<1) :
    ContinuousOn (jacWeight ρ) (Set.Icc (0:ℝ) 1) := by
  have hC : Continuous (fun y : ℝ => sqrt (1-ρ*y)) := by fun_prop
  apply hC.continuousOn.inv₀
  intro y hy
  have hp : ρ*y≤ρ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hy.2 hρ0
  exact (sqrt_pos.mpr (by linarith only [hp,hρ1] : 0<1-ρ*y)).ne'

theorem jacWeight_mono {ρ : ℝ} (hρ0 : 0≤ρ) (hρ1 : ρ<1) :
    MonotoneOn (jacWeight ρ) (Set.Icc (0:ℝ) 1) := by
  intro x hx y hy hxy
  have hp : ρ*y≤ρ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hy.2 hρ0
  have hyP : 0<sqrt (1-ρ*y) := sqrt_pos.mpr (by linarith only [hp,hρ1])
  unfold jacWeight
  apply inv_anti₀ hyP
  exact sqrt_le_sqrt (sub_le_sub_left (mul_le_mul_of_nonneg_left hxy hρ0) 1)

#print axioms fitted_mass_stirling_scaled
#print axioms jacWeight_continuousOn
#print axioms jacWeight_mono
end SharpKL
