import SharpKLUniformMesh

namespace SharpKL
open Real Set MeasureTheory
open scoped BigOperators

/-- Exact finite real integral comparison for directed bounds on a rational
uniform mesh. The verifier supplies each cap separately. -/
theorem unit_integral_upper_mesh {f : ℝ → ℝ} {N : ℕ} (hN : 0<N)
    (hF : ContinuousOn f (Icc (0:ℝ) 1)) (C : ℕ → ℝ)
    (hC : ∀ j<N, ∀ t ∈ Icc ((j:ℝ)/(N:ℝ)) (((j+1:ℕ):ℝ)/(N:ℝ)), f t≤C j) :
    (∫ t in (0:ℝ)..1, f t) ≤ (∑ j ∈ Finset.range N, (1/(N:ℝ))*C j) := by
  let x := fun j : ℕ => (j:ℝ)/(N:ℝ)
  have hNR : (0:ℝ)<N := by exact_mod_cast hN
  have hxM (j : ℕ) (hj : j≤N) : x j≤1 :=
    (div_le_one hNR).2 (by exact_mod_cast hj)
  have hxZ (j : ℕ) : 0≤x j := by dsimp [x]; positivity
  have hxS (j : ℕ) : x j≤x (j+1) := by
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hNR.le
  have hfInt : IntervalIntegrable f volume 0 1 :=
    hF.intervalIntegrable_of_Icc (by norm_num)
  have hi {l r : ℝ} (hl : 0≤l) (hr : r≤1) (hlr : l≤r) :
      IntervalIntegrable f volume l r := by
    apply hfInt.mono_set
    rw [uIcc_of_le hlr,uIcc_of_le (by norm_num : (0:ℝ)≤1)]
    exact Icc_subset_Icc hl hr
  have hA (m : ℕ) (hm : m≤N) :
      (∫ t in (0:ℝ)..x m, f t) ≤ (∑ j ∈ Finset.range m, (1/(N:ℝ))*C j) := by
    induction m with
    | zero => simp [x]
    | succ m ih =>
      have hmr : m<N := hm
      have hComp : (∫ t in x m..x (m+1), f t) ≤ ∫ _t in x m..x (m+1), C m := by
        exact intervalIntegral.integral_mono_on (hxS m) (hi (hxZ m) (hxM _ hm) (hxS m))
          (continuous_const.intervalIntegrable _ _) (hC m hmr)
      rw [intervalIntegral.integral_const,smul_eq_mul] at hComp
      have he : x (m+1)-x m=1/(N:ℝ) := by dsimp [x]; push_cast; ring
      rw [he] at hComp
      rw [Finset.sum_range_succ,←intervalIntegral.integral_add_adjacent_intervals
        (hi le_rfl (hxM _ hmr.le) (hxZ m)) (hi (hxZ m) (hxM _ hm) (hxS m))]
      exact add_le_add (ih hmr.le) hComp
  have hE : x N=1 := div_self hNR.ne'
  have h := hA N le_rfl
  rw [hE] at h
  exact h

#print axioms unit_integral_upper_mesh
end SharpKL
