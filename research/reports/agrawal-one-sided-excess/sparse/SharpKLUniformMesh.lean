import SharpKLScaledStirling

namespace SharpKL
open Real Set MeasureTheory
open scoped BigOperators

private theorem sq_mem_unit {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : x^2 ∈ Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _,by simpa using pow_le_pow_left₀ hx.1 hx.2 2⟩

/-- The uniform lattice may end before 1. The continuum integral goes all
the way to 1; the omitted fractional cell does not enter the sum. -/
theorem uniform_mesh_bound {g h : ℝ → ℝ} {c Y C₀ C₁ B : ℝ} (m : ℕ)
    (hB : 0<B) (hm : (m:ℝ)≤B) (hc : c ∈ Icc (0:ℝ) 1)
    (hY : Y ∈ Icc (0:ℝ) 1) (hYp : 0<Y)
    (hgCont : ContinuousOn g (Icc 0 1)) (hhCont : ContinuousOn h (Icc 0 1))
    (hUp : MonotoneOn g (Icc 0 c)) (hDn : AntitoneOn g (Icc c 1))
    (hMono : MonotoneOn h (Icc 0 1)) (hOne : 1≤h 0)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, 0≤g t)
    (hC₀ : ∀ t ∈ Icc (0:ℝ) Y, g t≤C₀)
    (hC₁ : ∀ t ∈ Icc (0:ℝ) 1, g t≤C₁) :
    (∑ j ∈ Finset.range m, (1/B)/sqrt (((j+1:ℕ):ℝ)/B)*
      (g (((j+1:ℕ):ℝ)/B)*h (((j+1:ℕ):ℝ)/B)))
      ≤ 2*(∫ t in (0:ℝ)..1, g (t^2)*h (t^2)) +
        min ((2*sqrt (1/B))*((2*h 1-1)*C₁))
          ((2*sqrt (1/B))*((2*h Y-1)*C₀)+(2*(1/B)/sqrt Y)*((2*h 1-1)*C₁)) := by
  let x := fun j : ℕ => min 1 ((j:ℝ)/B)
  have hNonneg (j : ℕ) : 0≤(j:ℝ)/B := by positivity
  have hZero : x 0=0 := by simp [x]
  have hMem (j : ℕ) : x j ∈ Icc (0:ℝ) 1 :=
    ⟨le_min (by norm_num) (hNonneg j),min_le_left _ _⟩
  have hStep (j : ℕ) : x j≤x (j+1) := by
    apply min_le_min le_rfl
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hB.le
  have hWidth (j : ℕ) : x (j+1)-x j≤1/B := by
    dsimp [x]
    by_cases h : (j:ℝ)/B≤1
    · rw [min_eq_right h]
      calc
        _ ≤ (((j+1:ℕ):ℝ)/B)-(j:ℝ)/B := sub_le_sub_right (min_le_right _ _) _
        _ = _ := by push_cast; ring
    · have hz : 1≤(j:ℝ)/B := le_of_not_ge h
      have hz' := hz.trans (div_le_div_of_nonneg_right
        (show (j:ℝ)≤((j+1:ℕ):ℝ) by exact_mod_cast Nat.le_succ j) hB.le)
      rw [min_eq_left hz,min_eq_left hz',sub_self]
      positivity
  let f := fun t : ℝ => g (t^2)*h (t^2)
  have hfCont : ContinuousOn f (Icc (0:ℝ) 1) := by
    apply (hgCont.mul hhCont).comp (by fun_prop : ContinuousOn (fun t : ℝ => t^2) (Icc 0 1))
    exact fun t ht => sq_mem_unit ht
  have hfInt : IntervalIntegrable f volume 0 1 :=
    hfCont.intervalIntegrable_of_Icc (by norm_num)
  have hInt (j : ℕ) : IntervalIntegrable f volume (sqrt (x j)) (sqrt (x (j+1))) := by
    apply hfInt.mono_set
    rw [uIcc_of_le (sqrt_le_sqrt (hStep j)),uIcc_of_le (by norm_num : (0:ℝ)≤1)]
    apply Icc_subset_Icc (sqrt_nonneg _)
    simpa using sqrt_le_sqrt (hMem (j+1)).2
  have hI : (∫ t in (0:ℝ)..sqrt (x m), f t) ≤ ∫ t in (0:ℝ)..1, f t := by
    apply intervalIntegral.integral_mono_interval le_rfl (sqrt_nonneg _)
      (by simpa using sqrt_le_sqrt (hMem m).2) _ hfInt
    filter_upwards [ae_restrict_mem (s:=Ioc (0:ℝ) 1) measurableSet_Ioc] with t ht
    have hs := sq_mem_unit (Ioc_subset_Icc_self ht)
    have hh0 := hMono (show (0:ℝ)∈Icc (0:ℝ) 1 from ⟨le_rfl,by norm_num⟩) hs hs.1
    exact mul_nonneg (hg _ hs) (by linarith only [hOne,hh0])
  have hG := weighted_mesh_unimodal_global (x:=x) m hc hUp hDn hMono hOne hg hC₁
    hZero hMem hStep hWidth hInt
  have hS := weighted_mesh_unimodal_product (x:=x) m hc hY hYp (by positivity)
    hUp hDn hMono hOne hg hC₀ hC₁ hZero hMem hStep hWidth hInt
  have hEq (j : ℕ) (hj : j≤m) : x j=(j:ℝ)/B := by
    dsimp [x]
    apply min_eq_right
    apply (div_le_one hB).2
    exact (show (j:ℝ)≤(m:ℝ) by exact_mod_cast hj).trans hm
  have hSum :
      (∑ j ∈ Finset.range m, (1/B)/sqrt (((j+1:ℕ):ℝ)/B)*
        (g (((j+1:ℕ):ℝ)/B)*h (((j+1:ℕ):ℝ)/B))) =
      ∑ j ∈ Finset.range m, (x (j+1)-x j)/sqrt (x (j+1))*(g (x (j+1))*h (x (j+1))) := by
    apply Finset.sum_congr rfl
    intro j hj
    have h := Finset.mem_range.mp hj
    rw [hEq _ (Nat.succ_le_of_lt h),hEq _ h.le]
    have he : (((j+1:ℕ):ℝ)/B)-(j:ℝ)/B=1/B := by push_cast; ring
    rw [he]
  rw [hSum]
  change (∫ t in (0:ℝ)..sqrt (x m), g (t^2)*h (t^2)) ≤
    (∫ t in (0:ℝ)..1, g (t^2)*h (t^2)) at hI
  rw [add_min]
  exact le_min (by linarith only [hG,hI]) (by linarith only [hS,hI])

#print axioms uniform_mesh_bound
end SharpKL
