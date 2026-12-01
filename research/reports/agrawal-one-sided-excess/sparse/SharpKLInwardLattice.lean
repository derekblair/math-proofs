import SharpKLInwardHalves
import SharpKLOutwardLattice

namespace SharpKL
open Real Set MeasureTheory
open scoped BigOperators

noncomputable def meshIntegralBudget (g h : ℝ → ℝ) (B Y C₀ C₁ : ℝ) : ℝ :=
    2*(∫ t in (0:ℝ)..1, g (t^2)*h (t^2)) +
      min ((2*sqrt (1/B))*((2*h 1-1)*C₁))
        ((2*sqrt (1/B))*((2*h Y-1)*C₀)+(2*(1/B)/sqrt Y)*((2*h 1-1)*C₁))

/-- Analytic transfer on the inward branch. Both half meshes are bounded
by continuous integrals and scalar errors. On the left, the kernel is
exactly zero before 2p. On the right, use an arbitrary cutoff and the
decreasing tail envelope. The all-success atom stays separate. -/
theorem inward_lattice_to_continuum {n : ℕ} (hn : 0<n) {p a Y : ℝ}
    (hp : 0<p) (hp' : p≤1/2) (ha : 0≤a) (hY : Y ∈ Icc (0:ℝ) 1) (hYp : 0<Y) :
    let B := (n:ℝ)/2
    let σ := a*(n:ℝ)
    let w := jacWeight (1/2)
    let C := exp (-1:ℝ)
    2*a*sqrt a*deriv (signedMoment n p) (1-a) ≤
      2*sqrt a*tailKernel (inwardRightZ p σ 0) +
      sqrt (σ/π)*(meshIntegralBudget (inwardLeftG p σ) w B (2*p) 0 C +
        meshIntegralBudget (inwardRightG p σ) w B Y (tailKernel (inwardRightZ p σ Y)) C) := by
  dsimp only
  let B := (n:ℝ)/2
  let σ := a*(n:ℝ)
  let w := jacWeight (1/2)
  let C := exp (-1:ℝ)
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hB : 0<B := by dsimp [B]; positivity
  have hM : ((n/2:ℕ):ℝ)≤B := by
    have hD : (2:ℝ)*((n/2:ℕ):ℝ)≤n := by exact_mod_cast (show 2*(n/2)≤n by omega)
    dsimp [B]
    linarith only [hD]
  have hp1 : p<1 := by linarith only [hp']
  have hσ : 0≤σ := by dsimp [σ]; positivity
  have hLY : 2*p ∈ Icc (0:ℝ) 1 := ⟨by positivity,by linarith only [hp']⟩
  have hLYp : 0<2*p := by positivity
  have hArgL {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : y/2 ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
  have hArgR {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : 1-y/2 ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
  have hZL : MonotoneOn (inwardLeftZ p σ) (Icc (0:ℝ) 1) := by
    intro x hx y hy hxy
    exact mul_le_mul_of_nonneg_left ((unitUpperKL_mono hp hp1) (hArgL hx) (hArgL hy)
      (div_le_div_of_nonneg_right hxy (by norm_num))) hσ
  have hZR : AntitoneOn (inwardRightZ p σ) (Icc (0:ℝ) 1) := by
    intro x hx y hy hxy
    exact mul_le_mul_of_nonneg_left ((unitUpperKL_mono hp hp1) (hArgR hy) (hArgR hx)
      (by linarith only [hxy])) hσ
  have hCL : Continuous (inwardLeftZ p σ) := by
    unfold inwardLeftZ
    exact continuous_const.mul ((unitUpperKL_continuous p).comp (by fun_prop))
  have hCR : Continuous (inwardRightZ p σ) := by
    unfold inwardRightZ
    exact continuous_const.mul ((unitUpperKL_continuous p).comp (by fun_prop))
  have hK : Continuous kernel := by unfold kernel; fun_prop
  have hW : ContinuousOn w (Icc (0:ℝ) 1) :=
    jacWeight_continuousOn (by norm_num) (by norm_num)
  have hWm : MonotoneOn w (Icc (0:ℝ) 1) := jacWeight_mono (by norm_num) (by norm_num)
  have hW0 : 1≤w 0 := (jacWeight_zero _).ge
  have hU (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : 0≤unitUpperKL p y :=
    unitKL_nonneg hp hp1 ⟨hp.le.trans (le_max_left _ _),max_le hp1.le hy.2⟩
  have hG (z : ℝ) (hz : 0≤z) : 0≤kernel z := by unfold kernel; positivity
  obtain ⟨cL,hcL,hUL,hDL⟩ := kernel_of_mono_unimodal hCL.continuousOn hZL
  obtain ⟨cR,hcR,hUR,hDR⟩ := kernel_of_anti_unimodal hCR hZR
  have hZero (t : ℝ) (ht : t ∈ Icc (0:ℝ) (2*p)) : inwardLeftG p σ t≤0 := by
    unfold inwardLeftG inwardLeftZ unitUpperKL
    rw [max_eq_left (by linarith only [ht.2] : t/2≤p),unitKL_at_mean,mul_zero]
    simp [kernel]
  have hTail (t : ℝ) (ht : t ∈ Icc (0:ℝ) Y) :
      inwardRightG p σ t≤tailKernel (inwardRightZ p σ Y) :=
    kernel_le_tailKernel (hZR ⟨ht.1,ht.2.trans hY.2⟩ hY ht.2)
  have hL := uniform_mesh_bound (n/2) hB hM hcL hLY hLYp (hK.comp hCL).continuousOn hW
    hUL hDL hWm hW0 (fun t ht => hG _ (mul_nonneg hσ (hU _ (hArgL ht)))) hZero
    (fun t _ => kernel_peak (inwardLeftZ p σ t))
  have hR := uniform_mesh_bound (n/2) hB hM hcR hY hYp (hK.comp hCR).continuousOn hW
    hUR hDR hWm hW0 (fun t ht => hG _ (mul_nonneg hσ (hU _ (hArgR ht)))) hTail
    (fun t _ => kernel_peak (inwardRightZ p σ t))
  have hAtom := mul_le_mul_of_nonneg_left
    (kernel_le_tailKernel (le_rfl : inwardRightZ p σ 0 ≤ inwardRightZ p σ 0))
    (by positivity : 0≤2*sqrt a)
  apply (inward_lattice_halves hn hp hp1 ha).trans
  exact add_le_add hAtom (mul_le_mul_of_nonneg_left (add_le_add hL hR) (by positivity))

#print axioms inward_lattice_to_continuum
end SharpKL
