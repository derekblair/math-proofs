import SharpKLInwardCell
import SharpKLOutwardTerminalTools

namespace SharpKL
open Real Set MeasureTheory

theorem inward_tail_anti : Antitone tailKernel := by
  intro x y hxy
  by_cases hx : 1≤x
  · simp only [tailKernel,ite_eq_left hx,ite_eq_left (hx.trans hxy)]
    exact kernel_anti hx (hx.trans hxy) hxy
  · by_cases hy : 1≤y
    · simpa only [tailKernel,ite_eq_right hx,ite_eq_left hy] using kernel_peak y
    · simp only [tailKernel,ite_eq_right hx,ite_eq_right hy,le_refl]

/-- A physical right score uses a fixed observed fraction, unlike the
mean-moving cells. It is smallest at the upper p and lower σ corners. -/
theorem inward_right_score_corner {p p₁ σ σ₀ Y : ℝ}
    (hp : 0<p) (hp₁ : p₁≤1/2) (hPP : p≤p₁)
    (hσ₀ : 0≤σ₀) (hσσ : σ₀≤σ) (hY : Y∈Icc (0:ℝ) 1) :
    inwardRightZ p₁ σ₀ Y ≤ inwardRightZ p σ Y := by
  have h1 : p₁<1 := by linarith only [hp₁]
  have hr : 1-Y/2∈Icc p₁ 1 := ⟨by linarith only [hp₁,hY.2],by linarith only [hY.1]⟩
  have hr' : 1-Y/2∈Icc p 1 := ⟨hPP.trans hr.1,hr.2⟩
  let r := 1-Y/2
  have he : unitKL p₁ r≤unitKL p r :=
    score_antitone_pair (r*log r+(1-r)*log (1-r))
      (k:=r) (l:=1-r) (by ring_nf; norm_num) hp hPP h1
        (by have hh : p₁≤r := hr.1; linarith only [hh])
  unfold inwardRightZ unitUpperKL
  rw [max_eq_right hr.1,max_eq_right hr'.1]
  exact mul_le_mul hσσ he (unitKL_nonneg (hp.trans_le hPP) h1
    ⟨(hp.le.trans hPP).trans hr.1,hr.2⟩) (hσ₀.trans hσσ)

noncomputable def inwardVariation : ℝ := (2*sqrt 2-1)*exp (-1:ℝ)

noncomputable def inwardLeftAllowance (δ p₀ : ℝ) : ℝ :=
  min (2*sqrt δ) (2*δ/sqrt (2*p₀))*inwardVariation

noncomputable def inwardRightAllowance (δ p₁ σ₀ Y : ℝ) : ℝ :=
  min ((2*sqrt δ)*inwardVariation)
    ((2*sqrt δ)*((2*jacWeight (1/2) Y-1)*tailKernel (inwardRightZ p₁ σ₀ Y))+
      (2*δ/sqrt Y)*inwardVariation)

private theorem inward_variation_eq :
    (2*jacWeight (1/2) 1-1)*exp (-1:ℝ)=inwardVariation := by
  unfold inwardVariation jacWeight
  rw [show (1:ℝ)-1/2*1=2⁻¹ by norm_num,←sqrt_inv,inv_inv]

private theorem weight_one_le {Y : ℝ} (hY : Y∈Icc (0:ℝ) 1) :
    1≤jacWeight (1/2) Y := by
  exact (jacWeight_zero (1/2)).symm.le.trans
    (jacWeight_mono (ρ:=1/2) (by norm_num) (by norm_num) ⟨le_rfl,zero_le_one⟩ hY hY.1)

/-- A single real box allowance controls the exact lattice transfer.
The integer certificate only has to round these monotone expressions. -/
theorem inward_moving_allowance {n : ℕ} (hn : 0<n) {p p₀ p₁ a σ₀ σ₁ H Y δ : ℝ}
    (hp₀ : 0<p₀) (hp₁ : p₁≤1/2) (hp : p∈Icc p₀ p₁)
    (ha : 0≤a) (hσ₀ : 0≤σ₀) (hσ : a*(n:ℝ)∈Icc σ₀ σ₁)
    (hH : 0<H) (hMass : H≤(n:ℝ)*p)
    (hδ : δ=2*p₁/H) (hY : Y∈Icc (0:ℝ) 1) (hYp : 0<Y) :
    let F := fun r => kernel ((a*(n:ℝ))*unitUpperKL p r)
    let I := (∫ u in (0:ℝ)..1, movingLower p F u)+(∫ u in (0:ℝ)..1, movingUpper p F u)
    2*a*sqrt a*deriv (signedMoment n p) (1-a) ≤
      sqrt ((a*(n:ℝ))/π)*(2*I+inwardLeftAllowance δ p₀+inwardRightAllowance δ p₁ σ₀ Y)+
      2*sqrt (σ₁*p₁/H)*tailKernel (inwardRightZ p₁ σ₀ 0) := by
  dsimp only
  let B := (n:ℝ)/2
  let σ := a*(n:ℝ)
  let F := fun r => kernel (σ*unitUpperKL p r)
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hB : 0<B := by dsimp [B]; positivity
  have hpP : 0<p := hp₀.trans_le hp.1
  have hpH : p≤1/2 := hp.2.trans hp₁
  have hδcmp : 1/B≤δ := by
    rw [hδ]
    apply (div_le_div_iff₀ hB hH).2
    have hh := mul_le_mul_of_nonneg_left hp.2 hnR.le
    dsimp [B]
    nlinarith only [hMass,hh]
  have hδ0 : 0≤δ := (by positivity : 0≤1/B).trans hδcmp
  have hM := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hδcmp) (by norm_num : (0:ℝ)≤2)
  have hV : 0 ≤ inwardVariation := by
    rw [←inward_variation_eq]
    have h := weight_one_le (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
    exact mul_nonneg (by linarith only [h]) (exp_pos _).le
  have hLateL : 2*(1/B)/sqrt (2*p)≤2*δ/sqrt (2*p₀) := by
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hδcmp (by norm_num)) (sqrt_nonneg _)).trans
    exact div_le_div_of_nonneg_left (by positivity) (sqrt_pos.2 (by positivity))
      (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hp.1 (by norm_num)))
  have hLateR : 2*(1/B)/sqrt Y≤2*δ/sqrt Y :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hδcmp (by norm_num)) (sqrt_nonneg _)
  have hEL :
      min ((2*sqrt (1/B))*inwardVariation) ((2*(1/B)/sqrt (2*p))*inwardVariation)
        ≤ inwardLeftAllowance δ p₀ := by
    unfold inwardLeftAllowance
    rw [min_mul_of_nonneg _ _ hV]
    exact min_le_min (mul_le_mul_of_nonneg_right hM hV) (mul_le_mul_of_nonneg_right hLateL hV)
  have hYw := weight_one_le hY
  have hWY : 0≤2*jacWeight (1/2) Y-1 := by linarith only [hYw]
  have hYtail := inward_tail_anti (inward_right_score_corner hpP hp₁ hp.2 hσ₀ hσ.1 hY)
  have hET : (2*jacWeight (1/2) Y-1)*tailKernel (inwardRightZ p σ Y) ≤
      (2*jacWeight (1/2) Y-1)*tailKernel (inwardRightZ p₁ σ₀ Y) :=
    mul_le_mul_of_nonneg_left hYtail hWY
  have hER :
      min ((2*sqrt (1/B))*inwardVariation)
        ((2*sqrt (1/B))*((2*jacWeight (1/2) Y-1)*tailKernel (inwardRightZ p σ Y))+
          (2*(1/B)/sqrt Y)*inwardVariation) ≤ inwardRightAllowance δ p₁ σ₀ Y := by
    unfold inwardRightAllowance
    exact min_le_min (mul_le_mul_of_nonneg_right hM hV)
      (add_le_add (mul_le_mul hM hET (mul_nonneg hWY (tailKernel_nonneg _)) (by positivity))
        (mul_le_mul_of_nonneg_right hLateR hV))
  have hAT := inward_tail_anti (inward_right_score_corner hpP hp₁ hp.2 hσ₀ hσ.1
    (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,zero_le_one⟩))
  have hA : a≤σ₁*p₁/H := by
    apply (le_div_iff₀ hH).2
    calc
      a*H ≤ a*((n:ℝ)*p) := mul_le_mul_of_nonneg_left hMass ha
      _ = σ*p := by unfold σ; ring
      _ ≤ σ₁*p₁ := mul_le_mul hσ.2 hp.2 hpP.le (hσ₀.trans (hσ.1.trans hσ.2))
  have hAtom :=
    mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hA) (by norm_num : (0:ℝ)≤2))
      hAT (tailKernel_nonneg _) (by positivity : 0≤2*sqrt (σ₁*p₁/H))
  have hI := inward_gated_moving_integrals (σ:=σ) hpP hpH
  change _ + _ = (∫ u in (0:ℝ)..1, movingLower p F u)+
    (∫ u in (0:ℝ)..1, movingUpper p F u) at hI
  have hh := inward_lattice_to_continuum hn hpP hpH ha hY hYp
  dsimp only at hh
  change _ ≤ 2*sqrt a*tailKernel (inwardRightZ p σ 0)+sqrt (σ/π)*
    (meshIntegralBudget (inwardLeftG p σ) (jacWeight (1/2)) B (2*p) 0 (exp (-1:ℝ))+
    meshIntegralBudget (inwardRightG p σ) (jacWeight (1/2)) B Y
      (tailKernel (inwardRightZ p σ Y)) (exp (-1:ℝ))) at hh
  apply hh.trans
  unfold meshIntegralBudget
  simp only [mul_zero,zero_add,inward_variation_eq]
  have hTogether := add_le_add hEL hER
  have hAux := mul_le_mul_of_nonneg_left hTogether (sqrt_nonneg (σ/π))
  dsimp only [σ,F] at hI hAux hAtom ⊢
  nlinarith only [hI,hAux,hAtom,
    congrArg (fun x : ℝ => sqrt ((a*(n:ℝ))/π)*2*x) hI]

#print axioms inward_right_score_corner
#print axioms inward_moving_allowance
end SharpKL
