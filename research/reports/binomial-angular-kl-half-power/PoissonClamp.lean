import PoissonAngular

namespace BinomialAngularKL
open MeasureTheory Set Real Filter
open scoped Topology

/-- Shift a bounded half-line kernel toward its mode and add the missing plateau. -/
theorem integral_clamp_shift_le {f : ℝ → ℝ} {r c : ℝ}
    (hr : 0 ≤ r) (hc : 0 ≤ c)
    (hf : ContinuousOn f (Icc 0 r)) (hn : ∀ x ∈ Icc 0 r, 0 ≤ f x)
    (hfr : f r = 1) :
    (∫ s in (0:ℝ)..(r+c), f (min (s+c) r)) ≤ (∫ s in (0:ℝ)..r, f s) + 2*c := by
  have hnon : 0 ≤ ∫ s in (0:ℝ)..r, f s := intervalIntegral.integral_nonneg hr hn
  by_cases h : c ≤ r
  · let g := fun s : ℝ => f (min (s+c) r)
    have hg : ContinuousOn g (Icc 0 (r+c)) := by
      apply hf.comp (by fun_prop)
      intro x hx
      exact ⟨le_min (by linarith [hx.1]) hr, min_le_right _ _⟩
    have hmid : 0 ≤ r-c := sub_nonneg.mpr h
    have hlast : r-c ≤ r+c := by linarith
    have hleft : IntervalIntegrable g volume 0 (r-c) :=
      (hg.mono (Icc_subset_Icc_right hlast)).intervalIntegrable_of_Icc hmid
    have hright : IntervalIntegrable g volume (r-c) (r+c) :=
      (hg.mono (Icc_subset_Icc_left hmid)).intervalIntegrable_of_Icc hlast
    have he₁ : (∫ s in (0:ℝ)..(r-c), g s) = ∫ s in c..r, f s := by
      calc
        _ = ∫ s in (0:ℝ)..(r-c), f (s+c) := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [uIcc_of_le hmid] at hx
          simp [g, min_eq_left (show x+c ≤ r by linarith [hx.2])]
        _ = _ := by
          simp
    have he₂ : (∫ s in (r-c)..(r+c), g s) = 2*c := by
      calc
        _ = ∫ _ : ℝ in (r-c)..(r+c), (1:ℝ) := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [uIcc_of_le hlast] at hx
          simp [g, min_eq_right (show r ≤ x+c by linarith [hx.1]), hfr]
        _ = _ := by simp; ring
    have hF₁ : IntervalIntegrable f volume 0 c := (hf.mono (Icc_subset_Icc_right h)).intervalIntegrable_of_Icc hc
    have hF₂ : IntervalIntegrable f volume c r := (hf.mono (Icc_subset_Icc_left hc)).intervalIntegrable_of_Icc h
    have hp : 0 ≤ ∫ s in (0:ℝ)..c, f s :=
      intervalIntegral.integral_nonneg hc (fun _ hx => hn _ (Icc_subset_Icc_right h hx))
    change (∫ s in (0:ℝ)..(r+c), g s) ≤ _
    rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright, he₁, he₂,
      ← intervalIntegral.integral_add_adjacent_intervals hF₁ hF₂]
    linarith
  · have hrc := add_nonneg hr hc
    have he : (∫ s in (0:ℝ)..(r+c), f (min (s+c) r)) = r+c := by
      calc
        _ = ∫ _ : ℝ in (0:ℝ)..(r+c), (1:ℝ) := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [uIcc_of_le hrc] at hx
          simp [min_eq_right (show r ≤ x+c by linarith [hx.1]), hfr]
        _ = _ := by simp
    rw [he]
    linarith

private theorem poisson_real_eq {R x : ℝ} (hR : 0 < R) :
    x*log (x/R)-x+R = x*log x-x*log R-x+R := by
  by_cases hx : x=0
  · simp [hx]
  · rw [log_div hx hR.ne']
    ring

theorem poissonAngle_continuous_left {r : ℝ} (hr : 0 < r) :
    Continuous (fun s => poissonAngle s r) := by
  let g : ℝ → ℝ := fun x => x*log x-x*log (r^2)-x+r^2
  have hg : Continuous g := by
    exact ((continuous_mul_log.sub (continuous_id.mul continuous_const)).sub continuous_id).add continuous_const
  have he : (fun s => poissonAngle s r) = g ∘ (fun s : ℝ => s^2) := by
    funext s
    exact poisson_real_eq (sq_pos_of_pos hr)
  rw [he]
  exact hg.comp (by fun_prop)

theorem poissonAngle_antitone_left {r : ℝ} (hr : 0 < r) :
    AntitoneOn (fun s => poissonAngle s r) (Icc 0 r) := by
  let R := r^2
  let g : ℝ → ℝ := fun x => x*log x-x*log R-x+R
  have hR : 0 < R := sq_pos_of_pos hr
  have hg : Continuous g :=
    ((continuous_mul_log.sub (continuous_id.mul continuous_const)).sub continuous_id).add continuous_const
  have hd (x : ℝ) (hx : 0<x) : HasDerivAt g (log x-log R) x := by
    have H := (((hasDerivAt_mul_log hx.ne').sub ((hasDerivAt_id x).mul_const (log R))).sub
      (hasDerivAt_id x)).add (hasDerivAt_const x R)
    convert H using 1
    · rfl
    · ring
  have hm : AntitoneOn g (Icc 0 R) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hg.continuousOn
    · rw [interior_Icc]
      exact fun x hx => (hd x hx.1).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hd x hx.1).deriv]
      exact sub_nonpos.mpr (log_le_log hx.1 hx.2.le)
  intro x hx y hy hxy
  have hx' : x^2 ∈ Icc 0 R := ⟨sq_nonneg _, pow_le_pow_left₀ hx.1 hx.2 _⟩
  have hy' : y^2 ∈ Icc 0 R := ⟨sq_nonneg _, pow_le_pow_left₀ hy.1 hy.2 _⟩
  have H := hm hx' hy' (pow_le_pow_left₀ hx.1 hxy _)
  simpa only [g, ← poisson_real_eq hR, poissonAngle, R] using H

theorem poissonAngle_exp_monotone_left {r : ℝ} (hr : 0 < r) :
    MonotoneOn (fun s => exp (-(poissonAngle s r))) (Icc 0 r) := by
  intro x hx y hy hxy
  exact exp_le_exp.mpr (neg_le_neg (poissonAngle_antitone_left hr hx hy hxy))

#print axioms integral_clamp_shift_le
#print axioms poissonAngle_exp_monotone_left
end BinomialAngularKL
