namespace AgrawalIV1
open Real Set MeasureTheory intervalIntegral

/-- A centered interval contains at least its midpoint value times its length
for a convex continuous density. -/
theorem intervalIntegral_midpoint_le_of_convex {f : ℝ → ℝ} {q d : ℝ} (hd : 0 ≤ d)
    (hf : ConvexOn ℝ (Icc (q-d) (q+d)) f)
    (hc : ContinuousOn f (Icc (q-d) (q+d))) :
    (2*d)*f q ≤ ∫ t in (q-d)..(q+d), f t := by
  have hab : q-d ≤ q+d := by linarith
  let g : ℝ → ℝ := fun t => f (2*q-t)
  have hMaps : MapsTo (fun t : ℝ => 2*q-t) (Icc (q-d) (q+d)) (Icc (q-d) (q+d)) := by
    intro t ht
    exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hg : ContinuousOn g (Icc (q-d) (q+d)) :=
    hc.comp ((show Continuous (fun t : ℝ => 2*q-t) by fun_prop).continuousOn) hMaps
  have hpt (t : ℝ) (ht : t ∈ Icc (q-d) (q+d)) : f q ≤ (f t+g t)/2 := by
    have H := hf.2 ht (hMaps ht) (show 0 ≤ (1/2:ℝ) by norm_num)
      (show 0 ≤ (1/2:ℝ) by norm_num) (show (1/2:ℝ)+(1/2)=1 by norm_num)
    simp only [smul_eq_mul,show (1/2:ℝ)*t+(1/2)*(2*q-t)=q by ring] at H
    dsimp [g]
    linarith
  have hA := hc.intervalIntegrable_of_Icc (μ:=volume) hab
  have hB := hg.intervalIntegrable_of_Icc (μ:=volume) hab
  have H := intervalIntegral.integral_mono_on (μ:=volume) hab (continuous_const.intervalIntegrable _ _)
    ((hA.add hB).div_const 2) hpt
  have he : (∫ t in (q-d)..(q+d), g t) = ∫ t in (q-d)..(q+d), f t := by
    dsimp [g]
    rw [intervalIntegral.integral_comp_sub_left f (2*q)]
    rw [show 2*q-(q+d)=q-d by ring,show 2*q-(q-d)=q+d by ring]
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_div,
    intervalIntegral.integral_add hA hB,he] at H
  linarith only [H]

/-- For a convex density, moving a fixed-length integration window attains
its largest value at an extreme starting point. -/
theorem intervalIntegral_shift_le_max {f : ℝ → ℝ} {l r d x : ℝ} (hd : 0 ≤ d)
    (hl : l ≤ x) (hr : x ≤ r) (hf : ConvexOn ℝ (Icc l (r+d)) f)
    (hc : ContinuousOn f (Icc l (r+d))) :
    (∫ t in x..(x+d), f t) ≤ max (∫ t in l..(l+d), f t) (∫ t in r..(r+d), f t) := by
  by_cases he : l=r
  · have hxr : x=r := le_antisymm hr (he ▸ hl)
    rw [hxr]
    exact le_max_right _ _
  have hlr : l < r := lt_of_le_of_ne (hl.trans hr) he
  let w := (x-l)/(r-l)
  have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hlr.le)
  have hw1 : w ≤ 1 := (div_le_one (sub_pos.mpr hlr)).2 (by linarith)
  have hshift (a : ℝ) (ha : l ≤ a) (har : a ≤ r) :
      ContinuousOn (fun t => f (t+a)) (Icc 0 d) := by
    apply hc.comp (by fun_prop)
    intro t ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hpoint (t : ℝ) (ht : t ∈ Icc 0 d) :
      f (t+x) ≤ (1-w)*f (t+l)+w*f (t+r) := by
    have hTl : t+l ∈ Icc l (r+d) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hTr : t+r ∈ Icc l (r+d) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have H := hf.2 hTl hTr (sub_nonneg.mpr hw1) hw (show 1-w+w=1 by ring)
    simp only [smul_eq_mul] at H
    have e : (1-w)*(t+l)+w*(t+r)=t+x := by dsimp [w]; field_simp [(sub_pos.mpr hlr).ne']; ring
    rwa [e] at H
  have hIl := (hshift l le_rfl hlr.le).intervalIntegrable_of_Icc (μ:=volume) hd
  have hIr := (hshift r hlr.le le_rfl).intervalIntegrable_of_Icc (μ:=volume) hd
  have hIx := (hshift x hl hr).intervalIntegrable_of_Icc (μ:=volume) hd
  have H := intervalIntegral.integral_mono_on (μ:=volume) hd hIx
    ((hIl.const_mul (1-w)).add (hIr.const_mul w)) hpoint
  rw [intervalIntegral.integral_add (hIl.const_mul _) (hIr.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_right f x,intervalIntegral.integral_comp_add_right f l,
    intervalIntegral.integral_comp_add_right f r] at H
  simp only [zero_add,add_comm d] at H
  refine H.trans ?_
  have hL := mul_le_mul_of_nonneg_left
    (le_max_left (∫ t in l..l+d, f t) (∫ t in r..r+d, f t)) (sub_nonneg.mpr hw1)
  have hR := mul_le_mul_of_nonneg_left
    (le_max_right (∫ t in l..l+d, f t) (∫ t in r..r+d, f t)) hw
  linarith only [hL,hR]

#print axioms intervalIntegral_midpoint_le_of_convex
#print axioms intervalIntegral_shift_le_max
end AgrawalIV1

namespace AgrawalIV1
open Real Set MeasureTheory intervalIntegral

private theorem invSqrt_convex_of_concave {s : Set ℝ} {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ s g) (hp : ∀ x ∈ s, 0 < g x) :
    ConvexOn ℝ s (fun x => (sqrt (g x))⁻¹) := by
  refine ⟨hg.1,?_⟩
  intro x hx y hy a b ha hb hab
  have hxg := hp x hx
  have hyg := hp y hy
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

noncomputable def centerAngle (u : ℝ) : ℝ := arcsin (sqrt u)

noncomputable def centerDensity (u : ℝ) : ℝ := (sqrt (u*(1-u)))⁻¹

theorem centerDensity_convex : ConvexOn ℝ (Ioo 0 1) centerDensity := by
  apply invSqrt_convex_of_concave (g:=fun u => u*(1-u))
  · refine ⟨convex_Ioo _ _,?_⟩
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    have h : 0 ≤ a*b*(x-y)^2 := by positivity
    have he : (a*x+b*y)*(1-(a*x+b*y)) -
        (a*(x*(1-x))+b*(y*(1-y))) = a*b*(x-y)^2 := by
      rw [show b=1-a by linarith]
      ring
    exact sub_nonneg.mp (he ▸ h)
  · intro x hx
    exact mul_pos hx.1 (sub_pos.2 hx.2)

theorem centerDensity_continuous : ContinuousOn centerDensity (Ioo 0 1) := by
  intro x hx
  have h : Continuous (fun u : ℝ => sqrt (u*(1-u))) := by fun_prop
  exact (h.continuousAt.inv₀ (sqrt_pos.2 (mul_pos hx.1 (sub_pos.2 hx.2))).ne').continuousWithinAt

theorem centerAngle_hasDerivAt {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    HasDerivAt centerAngle (centerDensity u/2) u := by
  have hs : 0 < sqrt u := sqrt_pos.2 hu
  have hs1 : sqrt u < 1 := by simpa using sqrt_lt_sqrt hu.le hu'
  have h1 := Real.hasDerivAt_arcsin (show sqrt u ≠ -1 by linarith) hs1.ne
  convert h1.comp u (Real.hasDerivAt_sqrt hu.ne') using 1
  · rfl
  · simp only [Function.comp_apply,centerDensity,sq_sqrt hu.le,Real.sqrt_mul hu.le]
    field_simp [hs.ne',(sqrt_pos.2 (sub_pos.2 hu')).ne']

theorem centerAngle_gap_eq_integral {l r : ℝ} (hl : 0 < l) (hr : r < 1) (hlr : l ≤ r) :
    centerAngle r-centerAngle l = (∫ u in l..r, centerDensity u/2) := by
  symm
  have hsub : Icc l r ⊆ Ioo (0:ℝ) 1 := fun _ hx => ⟨hl.trans_le hx.1,hx.2.trans_lt hr⟩
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    rw [uIcc_of_le hlr] at hx
    exact centerAngle_hasDerivAt (hsub hx).1 (hsub hx).2
  · exact ((centerDensity_continuous.mono hsub).intervalIntegrable_of_Icc hlr).div_const 2

/-- Lower bound on the width of an angular image of a centered cell. -/
theorem centerAngle_cell_weight {q d : ℝ} (hd : 0 ≤ d) (hlo : 0 < q-d) (hhi : q+d < 1) :
    d*centerDensity q ≤ centerAngle (q+d)-centerAngle (q-d) := by
  have hsub : Icc (q-d) (q+d) ⊆ Ioo (0:ℝ) 1 :=
    fun _ h => ⟨hlo.trans_le h.1,h.2.trans_lt hhi⟩
  have H := intervalIntegral_midpoint_le_of_convex hd (centerDensity_convex.subset hsub (convex_Icc _ _))
    (centerDensity_continuous.mono hsub)
  rw [centerAngle_gap_eq_integral hlo hhi (by linarith),intervalIntegral.integral_div]
  linarith only [H]

/-- Endpoint comparison for the width of any translated angular interval. -/
theorem centerAngle_half_gap_le {l r d x : ℝ} (hd : 0 ≤ d)
    (h0 : 0 < l) (h1 : r+d < 1) (hl : l ≤ x) (hr : x ≤ r) :
    centerAngle (x+d)-centerAngle x ≤
      max (centerAngle (l+d)-centerAngle l) (centerAngle (r+d)-centerAngle r) := by
  have hsub : Icc l (r+d) ⊆ Ioo (0:ℝ) 1 :=
    fun _ h => ⟨h0.trans_le h.1,h.2.trans_lt h1⟩
  have H := intervalIntegral_shift_le_max hd hl hr
    (centerDensity_convex.subset hsub (convex_Icc _ _)) (centerDensity_continuous.mono hsub)
  rw [centerAngle_gap_eq_integral (h0.trans_le hl) (by linarith) (by linarith),
    centerAngle_gap_eq_integral h0 (by linarith) (by linarith),
    centerAngle_gap_eq_integral (h0.trans_le (hl.trans hr)) h1 (by linarith)]
  simp only [intervalIntegral.integral_div]
  rcases le_total (∫ t in l..l+d, centerDensity t) (∫ t in r..r+d, centerDensity t) with h | h
  · rw [max_eq_right h] at H
    exact (div_le_div_of_nonneg_right H (by norm_num)).trans (le_max_right _ _)
  · rw [max_eq_left h] at H
    exact (div_le_div_of_nonneg_right H (by norm_num)).trans (le_max_left _ _)

#print axioms centerAngle_cell_weight
#print axioms centerAngle_half_gap_le
end AgrawalIV1
