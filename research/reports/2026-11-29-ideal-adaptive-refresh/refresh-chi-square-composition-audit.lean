import Mathlib

open Finset

namespace IdealRefreshChiSquare

theorem optimizedContraction (r : ℚ) :
    (1-2/3)*(5/8)*((4/9)*r)^2 = (10/243)*r^2 := by ring

theorem badFiberMoment (g : ℚ) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    2/3+(1-g)^2/3 ≤ 1-g/3 := by
  nlinarith [mul_nonneg hg0 (sub_nonneg.mpr hg1)]

/-- Core weighted step in composing conditional second moments. -/
theorem composeWeighted
    {α : Type*} (H : Finset α) (w s : α → ℝ) (e : ℝ)
    (hw : ∀ h ∈ H, 0 ≤ w h) (hs : ∀ h ∈ H, s h ≤ 1+e) :
    (∑ h ∈ H, w h * s h) ≤ (∑ h ∈ H, w h)*(1+e) := by
  calc
    _ ≤ ∑ h ∈ H, w h * (1+e) := by
      exact Finset.sum_le_sum (fun h hh => mul_le_mul_of_nonneg_left (hs h hh) (hw h hh))
    _ = _ := by rw [Finset.sum_mul]

end IdealRefreshChiSquare

#print axioms IdealRefreshChiSquare.optimizedContraction
#print axioms IdealRefreshChiSquare.badFiberMoment
#print axioms IdealRefreshChiSquare.composeWeighted
