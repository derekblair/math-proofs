import SharpKLUnitKL
import SharpKLLeaf
import Mathlib.Topology.Order.IntermediateValue

namespace SharpKL
open Real Set

noncomputable def unitUpperKL (p r : ℝ) : ℝ := unitKL p (max p r)

noncomputable def unitLowerKL (p r : ℝ) : ℝ := unitKL p (min p r)

theorem unitUpperKL_continuous (p : ℝ) : Continuous (unitUpperKL p) := by
  unfold unitUpperKL
  exact (unitKL_continuous p).comp (continuous_const.max continuous_id)

theorem unitLowerKL_continuous (p : ℝ) : Continuous (unitLowerKL p) := by
  unfold unitLowerKL
  exact (unitKL_continuous p).comp (continuous_const.min continuous_id)

theorem unitUpperKL_mono {p : ℝ} (hp : 0<p) (hp' : p<1) :
    MonotoneOn (unitUpperKL p) (Icc 0 1) := by
  intro x hx y hy hxy
  exact unitKL_mono hp hp'
    ⟨le_max_left _ _,max_le hp'.le hx.2⟩
    ⟨le_max_left _ _,max_le hp'.le hy.2⟩ (max_le_max le_rfl hxy)

theorem unitLowerKL_anti {p : ℝ} (hp : 0<p) (hp' : p<1) :
    AntitoneOn (unitLowerKL p) (Icc 0 1) := by
  intro x hx y hy hxy
  exact unitKL_antitone hp hp'
    ⟨le_min hp.le hx.1,min_le_left _ _⟩
    ⟨le_min hp.le hy.1,min_le_left _ _⟩ (min_le_min le_rfl hxy)

theorem gatedKernel_to_continuum {n k : ℕ} (hn : 0<n) (hk : k≤n) (p a : ℝ) :
    gatedKernel n k p a=kernel ((a*(n:ℝ))*unitUpperKL p ((k:ℝ)/(n:ℝ))) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  unfold gatedKernel unitUpperKL
  by_cases h : (n:ℝ)*p<(k:ℝ)
  · have hP := (lt_div_iff₀ hnR).2 (by simpa only [mul_comm] using h)
    rw [ite_eq_left h,max_eq_right hP.le, mul_assoc,unitKL_obs hn hk]
  · have hP := (div_le_iff₀ hnR).2 (by simpa only [mul_comm] using le_of_not_gt h)
    rw [ite_eq_right h,max_eq_left hP,unitKL_at_mean,mul_zero]
    simp [kernel]

theorem unitKL_reflect (p r : ℝ) : unitKL (1-p) (1-r)=unitKL p r := by
  unfold unitKL
  rw [show 1-(1-p)=p by ring,show 1-(1-r)=r by ring]
  ring

theorem unitLowerKL_reflect (p r : ℝ) : unitLowerKL p r=unitUpperKL (1-p) (1-r) := by
  unfold unitLowerKL unitUpperKL
  rw [show max (1-p) (1-r)=1-min p r by
    rcases le_total p r with h|h
    · rw [min_eq_left h,max_eq_left (by linarith only [h] : 1-r≤1-p)]
    · rw [min_eq_right h,max_eq_right (by linarith only [h] : 1-p≤1-r)]]
  exact (unitKL_reflect _ _).symm

/-- Kernel of a continuous nondecreasing argument, including both edge
cases where the level 1 is never crossed. -/
theorem kernel_of_mono_unimodal {z : ℝ → ℝ} (hc : ContinuousOn z (Icc (0:ℝ) 1))
    (hm : MonotoneOn z (Icc (0:ℝ) 1)) :
    ∃ c ∈ Icc (0:ℝ) 1, MonotoneOn (fun x => kernel (z x)) (Icc 0 c) ∧
      AntitoneOn (fun x => kernel (z x)) (Icc c 1) := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,by norm_num⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num,le_rfl⟩
  by_cases hL : z 1≤1
  · refine ⟨1,h1,?_,?_⟩
    · intro x hx y hy hxy
      exact kernel_mono ((hm hx h1 hx.2).trans hL) ((hm hy h1 hy.2).trans hL) (hm hx hy hxy)
    · intro x hx y hy hxy
      rw [le_antisymm hx.2 hx.1,le_antisymm hy.2 hy.1]
  by_cases hR : 1≤z 0
  · refine ⟨0,h0,?_,?_⟩
    · intro x hx y hy hxy
      rw [le_antisymm hx.2 hx.1,le_antisymm hy.2 hy.1]
    · intro x hx y hy hxy
      exact kernel_anti (hR.trans (hm h0 hx hx.1)) (hR.trans (hm h0 hy hy.1)) (hm hx hy hxy)
  obtain ⟨c,hc0,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤1) hc
    (show (1:ℝ)∈Icc (z 0) (z 1) from ⟨le_of_not_ge hR,le_of_not_ge hL⟩)
  refine ⟨c,hc0,?_,?_⟩
  · intro x hx y hy hxy
    have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.1,hx.2.trans hc0.2⟩
    have hy' : y ∈ Icc (0:ℝ) 1 := ⟨hy.1,hy.2.trans hc0.2⟩
    exact kernel_mono ((hm hx' hc0 hx.2).trans he.le) ((hm hy' hc0 hy.2).trans he.le) (hm hx' hy' hxy)
  · intro x hx y hy hxy
    have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hc0.1.trans hx.1,hx.2⟩
    have hy' : y ∈ Icc (0:ℝ) 1 := ⟨hc0.1.trans hy.1,hy.2⟩
    exact kernel_anti (he.ge.trans (hm hc0 hx' hx.1)) (he.ge.trans (hm hc0 hy' hy.1)) (hm hx' hy' hxy)

theorem kernel_of_anti_unimodal {z : ℝ → ℝ} (hc : Continuous z)
    (hm : AntitoneOn z (Icc (0:ℝ) 1)) :
    ∃ c ∈ Icc (0:ℝ) 1, MonotoneOn (fun x => kernel (z x)) (Icc 0 c) ∧
      AntitoneOn (fun x => kernel (z x)) (Icc c 1) := by
  let w := fun x : ℝ => 1-x
  have hMem {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : w x ∈ Icc (0:ℝ) 1 := by
    dsimp [w]
    exact ⟨sub_nonneg.mpr hx.2,by linarith only [hx.1]⟩
  have hc' : ContinuousOn (z ∘ w) (Icc 0 1) := (hc.comp (by unfold w; fun_prop)).continuousOn
  have hm' : MonotoneOn (z ∘ w) (Icc 0 1) := by
    intro x hx y hy hxy
    exact hm (hMem hy) (hMem hx) (sub_le_sub_left hxy 1)
  obtain ⟨c,hc0,hUp,hDn⟩ := kernel_of_mono_unimodal hc' hm'
  refine ⟨1-c,hMem hc0,?_,?_⟩
  · intro x hx y hy hxy
    have hx' : w x ∈ Icc c (1:ℝ) := by
      dsimp [w]
      exact ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
    have hy' : w y ∈ Icc c (1:ℝ) := by
      dsimp [w]
      exact ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
    have h := hDn hy' hx' (sub_le_sub_left hxy 1)
    simpa [Function.comp_apply,w] using h
  · intro x hx y hy hxy
    have hx' : w x ∈ Icc (0:ℝ) c := by
      dsimp [w]
      exact ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
    have hy' : w y ∈ Icc (0:ℝ) c := by
      dsimp [w]
      exact ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
    have h := hUp hy' hx' (sub_le_sub_left hxy 1)
    simpa [Function.comp_apply,w] using h

#print axioms gatedKernel_to_continuum
#print axioms unitLowerKL_reflect
#print axioms kernel_of_mono_unimodal
#print axioms kernel_of_anti_unimodal
end SharpKL
