import SharpKLOutwardHighIntensity
import SharpKLInwardDrop

namespace SharpKL
open Real Set MeasureTheory
open scoped BigOperators

theorem unweighted_right_mesh {f V : ℝ → ℝ} {x : ℕ → ℝ} {d : ℝ} (m : ℕ)
    (hd : 0≤d) (hx : ∀ j, x (j+1)-x j=d) (hc : Continuous f)
    (hV : Monotone V)
    (hRise : ∀ s t : ℝ, s≤t → f t-f s≤V t-V s) :
    (∑ j ∈ Finset.range m, d*f (x (j+1))) ≤
      (∫ t in x 0..x m, f t)+d*(V (x m)-V (x 0)) := by
  have hCell (j : ℕ) : d*f (x (j+1)) ≤
      (∫ t in x j..x (j+1), f t)+d*(V (x (j+1))-V (x j)) := by
    have hStep : x j≤x (j+1) := sub_nonneg.mp ((hx j).ge.trans' hd)
    have hm : (∫ _t in x j..x (j+1), f (x (j+1))-(V (x (j+1))-V (x j))) ≤
        (∫ t in x j..x (j+1),f t) := by
      apply intervalIntegral.integral_mono_on hStep
        (continuous_const.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
      intro t ht
      linarith only [hRise t (x (j+1)) ht.2,hV ht.1]
    rw [intervalIntegral.integral_const,smul_eq_mul,hx j] at hm
    linarith only [hm]
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ,←intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (x 0) (x m)) (hc.intervalIntegrable (x m) (x (m+1)))]
      linarith only [ih,hCell m]

theorem product_rise_envelope {g h : ℝ → ℝ} {c C H : ℝ}
    (hU : MonotoneOn g (Iic c)) (hD : AntitoneOn g (Ici c)) (hh : Antitone h)
    (hg0 : ∀ x, 0≤g x) (hgC : ∀ x, g x≤C) (hh0 : ∀ x, 0≤h x) (hhH : ∀ x, h x≤H) :
    ∃ V : ℝ → ℝ, Monotone V ∧ (∀ s t : ℝ, s≤t → g t*h t-g s*h s≤V t-V s) ∧
      (∀ x, 0≤V x) ∧ (∀ x, V x≤H*C) := by
  let G : ℝ → ℝ := fun x => g (min c x)
  have hH : 0≤H := (hh0 c).trans (hhH c)
  have hGM : Monotone G := fun s t hst =>
    hU (mem_Iic.mpr (min_le_left _ _)) (mem_Iic.mpr (min_le_left _ _)) (min_le_min le_rfl hst)
  have hR (s t : ℝ) (hst : s≤t) : g t-g s≤G t-G s := by
    by_cases ht : t≤c
    · simp only [G,min_eq_right (hst.trans ht),min_eq_right ht,le_refl]
    have hct : c≤t := le_of_not_ge ht
    by_cases hs : s≤c
    · dsimp [G]
      rw [min_eq_left hct,min_eq_right hs]
      linarith only [hD (mem_Ici.mpr le_rfl) (mem_Ici.mpr hct) hct]
    · have hcs : c≤s := le_of_not_ge hs
      dsimp [G]
      rw [min_eq_left hct,min_eq_left hcs]
      linarith only [hD hcs hct hst]
  refine ⟨fun x => H*G x,fun s t h => mul_le_mul_of_nonneg_left (hGM h) hH,?_,?_,?_⟩
  · intro s t hst
    have hV := (mul_le_mul_of_nonneg_right (hR s t hst) (hh0 s)).trans
      (mul_le_mul_of_nonneg_left (hhH s) (sub_nonneg.mpr (hGM hst)))
    have hW := mul_le_mul_of_nonneg_left (hh hst) (hg0 t)
    nlinarith only [hV,hW]
  · exact fun x => mul_nonneg hH (hg0 _)
  · exact fun x => mul_le_mul_of_nonneg_left (hgC _) hH

theorem outward_near_rise_envelope {p σ : ℝ} (hp : 0<p) (hp' : p≤1/2) (hσ : 0≤σ) :
    ∃ V : ℝ → ℝ, Monotone V ∧
      (∀ x y : ℝ, x≤y → nearDensity p σ y-nearDensity p σ x≤V y-V x) ∧
      (∀ x, 0≤V x) ∧ (∀ x, V x≤(sqrt (clipVar p 1))⁻¹*exp (-1)) := by
  have hp1 : p<1 := by linarith only [hp']
  obtain ⟨c,hU,hD⟩ := nearKernel_unimodal hp hp1 hσ
  exact product_rise_envelope hU hD (nearWeight_antitone hp hp')
    (nearKernel_nonneg hp hp1 hσ) (fun _ => kernel_peak _) (nearWeight_nonneg p)
    (nearWeight_bound hp hp')

#print axioms unweighted_right_mesh
#print axioms outward_near_rise_envelope
end SharpKL
