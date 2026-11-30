
open Real Set MeasureTheory intervalIntegral BigOperators

namespace AgrawalIV1

noncomputable def angularMeshIntegrand (n t : ℝ) : ℝ :=
  (sqrt (1-t^2/n))⁻¹

theorem angularMesh_positive {n t : ℝ} (hn : 1 < n) (ht : t ∈ Icc 0 1) :
    0 < 1-t^2/n := by
  have hs : t^2 ≤ 1 := by
    have h := pow_le_pow_left₀ ht.1 ht.2 2
    simpa using h
  have h := (div_lt_one (show 0 < n by linarith)).2 (hs.trans_lt hn)
  linarith

private theorem inv_convex_positive : ConvexOn ℝ (Ioi (0:ℝ)) (fun x : ℝ => x⁻¹) := by
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy a b ha hb hab
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  have hs : 0 < a*x+b*y := by
    rcases lt_or_eq_of_le ha with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos h hx0) (mul_nonneg hb hy0.le)
    · have hB : b=1 := by linarith
      simpa [←h,hB] using hy0
  simp only [smul_eq_mul]
  have he : a*x⁻¹+b*y⁻¹-(a*x+b*y)⁻¹ = a*b*(x-y)^2/(x*y*(a*x+b*y)) := by
    have heq : b=1-a := by linarith
    field_simp [hx0.ne',hy0.ne',hs.ne']
    rw [heq]
    ring
  exact sub_nonneg.1 (he.symm ▸ div_nonneg (by positivity) (by positivity))

theorem angularMesh_convex {n : ℝ} (hn : 1 < n) :
    ConvexOn ℝ (Icc 0 1) (angularMeshIntegrand n) := by
  let g : ℝ → ℝ := fun t => 1-t^2/n
  have hn0 : 0 < n := by linarith
  have hg : ConcaveOn ℝ (Icc 0 1) g := by
    refine ⟨convex_Icc _ _,?_⟩
    intro x hx y hy a b ha hb hab
    have he : g (a*x+b*y) - (a*g x+b*g y) = a*b*(x-y)^2/n := by
      dsimp [g]
      have hb' : b=1-a := by linarith
      rw [hb']
      ring
    simpa only [smul_eq_mul] using sub_nonneg.1 (he.symm ▸ div_nonneg (by positivity) hn0.le)
  refine ⟨convex_Icc 0 1,?_⟩
  intro x hx y hy a b ha hb hab
  have hxg : 0 < g x := angularMesh_positive hn hx
  have hyg : 0 < g y := angularMesh_positive hn hy
  have hC := hg.2 hx hy ha hb hab
  have hS := Real.strictConcaveOn_sqrt.concaveOn.2
    (show g x ∈ Ici 0 from hxg.le) (show g y ∈ Ici 0 from hyg.le) ha hb hab
  simp only [smul_eq_mul] at hC hS ⊢
  have hh : a*sqrt (g x)+b*sqrt (g y) ≤ sqrt (g (a*x+b*y)) :=
    hS.trans (sqrt_le_sqrt hC)
  have h0 : 0 < a*sqrt (g x)+b*sqrt (g y) := by
    rcases lt_or_eq_of_le ha with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos h (sqrt_pos.2 hxg)) (mul_nonneg hb (sqrt_nonneg _))
    · have hB : b=1 := by linarith
      simpa [←h,hB] using sqrt_pos.2 hyg
  have inv_le : (sqrt (g (a*x+b*y)))⁻¹ ≤ (a*sqrt (g x)+b*sqrt (g y))⁻¹ :=
    inv_anti₀ h0 hh
  have hInv := inv_convex_positive.2
    (show sqrt (g x) ∈ Ioi 0 from sqrt_pos.2 hxg)
    (show sqrt (g y) ∈ Ioi 0 from sqrt_pos.2 hyg) ha hb hab
  simp only [smul_eq_mul] at hInv
  exact inv_le.trans hInv

theorem angularMesh_continuousOn {n : ℝ} (hn : 1 < n) :
    ContinuousOn (angularMeshIntegrand n) (Icc 0 1) := by
  intro t ht
  have hg : Continuous (fun t : ℝ => sqrt (1-t^2/n)) := by fun_prop
  exact (hg.continuousAt.inv₀ (sqrt_pos.2 (angularMesh_positive hn ht)).ne').continuousWithinAt

/-- Integral upper bound by the chord of a convex function. -/
theorem intervalIntegral_le_trapezoid {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Icc a b) f) (hc : ContinuousOn f (Icc a b)) :
    (∫ t in a..b, f t) ≤ (b-a)/2*(f a+f b) := by
  let C := (f b-f a)/(b-a)
  let F : ℝ → ℝ := fun t => f a+C*(t-a)
  have hF (t) (ht : t ∈ Icc a b) : f t ≤ F t := by
    let q := (t-a)/(b-a)
    have h0 : 0 ≤ q := div_nonneg (sub_nonneg.2 ht.1) (sub_pos.2 hab).le
    have h1 : q ≤ 1 := (div_le_one (sub_pos.2 hab)).2 (by linarith [ht.2])
    have h := hf.2 (show a ∈ Icc a b from ⟨le_rfl,hab.le⟩)
      (show b ∈ Icc a b from ⟨hab.le,le_rfl⟩)
      (sub_nonneg.2 h1) h0 (show 1-q+q=1 by ring)
    simp only [smul_eq_mul] at h
    have ht : (1-q)*a+q*b=t := by dsimp [q]; field_simp [(sub_pos.2 hab).ne']; ring
    rw [ht] at h
    exact h.trans_eq (by dsimp [F,C,q]; ring)
  have hFC : Continuous F := by dsimp [F]; fun_prop
  have hI : (∫ t in a..b, f t) ≤ ∫ t in a..b, F t :=
    intervalIntegral.integral_mono_on hab.le (hc.intervalIntegrable_of_Icc hab.le)
      (hFC.intervalIntegrable _ _) hF
  have hD (t : ℝ) : HasDerivAt (fun x => f a*x+C/2*(x-a)^2) (F t) t := by
    have h := hasDerivAt_id t
    convert (h.const_mul (f a)).add ((((h.sub_const a).pow 2)).const_mul (C/2)) using 1
    · rfl
    · simp [F,id_eq] <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t)
    (hFC.intervalIntegrable _ _)] at hI
  exact hI.trans_eq (by dsimp [C]; field_simp [(sub_pos.2 hab).ne']; ring)

noncomputable def angularMeshError (n : ℝ) : ℝ :=
  2*sqrt (2/π)*(∫ t in sqrt (1/2)..1, angularMeshIntegrand n t)

theorem angularMeshError_four_panel {n : ℝ} (hn : 1 < n) :
    let a := sqrt (1/2:ℝ)
    let d := (1-a)/4
    angularMeshError n ≤ sqrt (2/π)*d*(angularMeshIntegrand n a +
      2*angularMeshIntegrand n (a+d) + 2*angularMeshIntegrand n (a+2*d) +
      2*angularMeshIntegrand n (a+3*d) + angularMeshIntegrand n 1) := by
  let a := sqrt (1/2:ℝ)
  let d := (1-a)/4
  let f := angularMeshIntegrand n
  let x := fun i : ℕ => a+(i:ℝ)*d
  have ha0 : 0 ≤ a := sqrt_nonneg _
  have ha1 : a < 1 := by
    dsimp only [a]
    simpa only [sqrt_one] using (sqrt_lt_sqrt (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ)<1))
  have hd : 0 < d := by dsimp [d]; linarith
  have hx0 : x 0=a := by simp [x]
  have hx4 : x 4=1 := by dsimp [x,d]; norm_num; ring
  have hmono : Monotone x := by
    intro i j h
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast h : (i:ℝ) ≤ j) hd.le) _
  have hx (i : ℕ) (hi : i ≤ 4) : x i ∈ Icc 0 1 := by
    have h0 := hmono (show 0 ≤ i by omega)
    have h1 := hmono hi
    exact ⟨ha0.trans (hx0 ▸ h0),hx4 ▸ h1⟩
  have hstep (i : ℕ) : x (i+1)-x i=d := by dsimp [x]; push_cast; ring
  have hle (i : ℕ) (hi : i < 4) :
      (∫ t in x i..x (i+1), f t) ≤ d/2*(f (x i)+f (x (i+1))) := by
    have hxi : x i < x (i+1) := by linarith only [hstep i,hd]
    have hsub : Icc (x i) (x (i+1)) ⊆ Icc (0:ℝ) 1 :=
      fun _ hv => ⟨(hx i hi.le).1.trans hv.1,hv.2.trans (hx (i+1) (by omega)).2⟩
    have H := intervalIntegral_le_trapezoid hxi
      ((angularMesh_convex hn).subset hsub (convex_Icc _ _))
      ((angularMesh_continuousOn hn).mono hsub)
    rwa [hstep] at H
  have hI (i : ℕ) (hi : i < 4) :
      IntervalIntegrable f volume (x i) (x (i+1)) := by
    have hle := hmono (show i ≤ i+1 by omega)
    have hsub : Icc (x i) (x (i+1)) ⊆ Icc (0:ℝ) 1 :=
      fun _ hv => ⟨(hx i hi.le).1.trans hv.1,hv.2.trans (hx (i+1) (by omega)).2⟩
    exact ((angularMesh_continuousOn hn).mono hsub).intervalIntegrable_of_Icc hle
  have hsum := Finset.sum_le_sum (s:=Finset.range 4)
    (fun i hi => hle i (Finset.mem_range.1 hi))
  rw [intervalIntegral.sum_integral_adjacent_intervals (a:=x) hI,hx0] at hsum
  norm_num [Finset.sum_range_succ] at hsum
  rw [hx4] at hsum
  have he : d/2*(f (x 0)+f (x 1)) + d/2*(f (x 1)+f (x 2)) +
      d/2*(f (x 2)+f (x 3)) + d/2*(f (x 3)+f (x 4)) =
      d/2*(f a+2*f (a+d)+2*f (a+2*d)+2*f (a+3*d)+f 1) := by
    rw [hx0,hx4]
    norm_num [x]
    ring
  have hh : (∫ t in a..1, f t) ≤ d/2*(f a+2*f (a+d)+2*f (a+2*d)+2*f (a+3*d)+f 1) := by
    rw [←he]
    convert hsum using 1 <;> try rw [hx4] <;> ring
  have H := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*sqrt (2/π) by positivity)
  change 2*sqrt (2/π)*(∫ t in a..1, f t) ≤
    sqrt (2/π)*d*(f a+2*f (a+d)+2*f (a+2*d)+2*f (a+3*d)+f 1)
  exact H.trans_eq (by ring)

/-- The sharper box-wise rate control uses the integer sample constraint. -/
theorem angular_rate_coupling {a T T_hi n n_lo : ℝ}
    (ha : 0 ≤ a) (hn : 0 < n_lo) (hn' : n_lo ≤ n)
    (hT : T = sqrt (a*n)) (hTh : T ≤ T_hi) :
    sqrt a ≤ T_hi/sqrt n_lo := by
  have hn0 : 0 < n := hn.trans_le hn'
  have hh : T ≥ 0 := hT ▸ sqrt_nonneg _
  have he : sqrt a = T/sqrt n := by
    rw [hT,sqrt_mul ha]
    field_simp [show sqrt n ≠ 0 by positivity]
  rw [he]
  exact (div_le_div_of_nonneg_left hh (sqrt_pos.2 hn) (sqrt_le_sqrt hn')).trans
    (div_le_div_of_nonneg_right hTh (sqrt_nonneg _))

#print axioms angularMesh_convex
#print axioms angularMeshError_four_panel
#print axioms angular_rate_coupling
end AgrawalIV1
