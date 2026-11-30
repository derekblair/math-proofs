import Mathlib

open Set MeasureTheory intervalIntegral

namespace AgrawalIV1

private theorem intervalIntegral_affine (c C m a b : ℝ) :
    (∫ x in a..b, c+C*(x-m)) =
      c*(b-a)+C/2*((b-m)^2-(a-m)^2) := by
  let A : ℝ → ℝ := fun x => c*x+C/2*(x-m)^2
  have hA (x : ℝ) : HasDerivAt A (c+C*(x-m)) x := by
    convert (((hasDerivAt_id x).const_mul c).add
      (((hasDerivAt_id x).sub_const m).pow 2 |>.const_mul (C/2))) using 1
    · rfl
    · simp [id_eq]
      ring
  have hint : IntervalIntegrable (fun x : ℝ => c+C*(x-m)) volume a b :=
    (show Continuous (fun x : ℝ => c+C*(x-m)) by fun_prop).intervalIntegrable _ _
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => hA x) hint]
  dsimp [A]
  ring

/-- Midpoint rule lower error, using derivative bounds separately on the half cells.
Only the derivative's one-sided deviations enter, with no second differentiability
assumption on the integrand. -/
theorem midpoint_cell_derivative_budget {f g : ℝ → ℝ} {m d L R : ℝ} (hd : 0 ≤ d)
    (hf : ∀ x ∈ Icc (m-d) (m+d), HasDerivAt f (g x) x)
    (hL : ∀ x ∈ Icc (m-d) m, g x ≤ g m+L)
    (hR : ∀ x ∈ Icc m (m+d), g m-R ≤ g x) :
    (2*d)*f m ≤ (∫ x in (m-d)..(m+d), f x) + (d^2/2)*(L+R) := by
  have hmL : m-d ≤ m := by linarith
  have hmR : m ≤ m+d := by linarith
  have subL : Icc (m-d) m ⊆ Icc (m-d) (m+d) :=
    fun _ hx => ⟨hx.1,hx.2.trans hmR⟩
  have subR : Icc m (m+d) ⊆ Icc (m-d) (m+d) :=
    fun _ hx => ⟨hmL.trans hx.1,hx.2⟩
  have contL : ContinuousOn f (Icc (m-d) m) :=
    fun x hx => (hf x (subL hx)).continuousAt.continuousWithinAt
  have contR : ContinuousOn f (Icc m (m+d)) :=
    fun x hx => (hf x (subR hx)).continuousAt.continuousWithinAt
  have diffL : DifferentiableOn ℝ f (interior (Icc (m-d) m)) :=
    fun x hx => (hf x (subL (interior_subset hx))).differentiableAt.differentiableWithinAt
  have diffR : DifferentiableOn ℝ f (interior (Icc m (m+d))) :=
    fun x hx => (hf x (subR (interior_subset hx))).differentiableAt.differentiableWithinAt
  have hl (x) (hx : x ∈ Icc (m-d) m) : f m+(g m+L)*(x-m) ≤ f x := by
    have hh := (convex_Icc (m-d) m).image_sub_le_mul_sub_of_deriv_le contL diffL
      (C := g m+L) (fun y hy => by
        rw [(hf y (subL (interior_subset hy))).deriv]; exact hL y (interior_subset hy))
      x hx m ⟨hmL,le_rfl⟩ hx.2
    linarith
  have hr (x) (hx : x ∈ Icc m (m+d)) : f m+(g m-R)*(x-m) ≤ f x := by
    have hh := (convex_Icc m (m+d)).mul_sub_le_image_sub_of_le_deriv contR diffR
      (C := g m-R) (fun y hy => by
        rw [(hf y (subR (interior_subset hy))).deriv]; exact hR y (interior_subset hy))
      m ⟨le_rfl,hmR⟩ x hx hx.1
    linarith
  have intL : IntervalIntegrable f volume (m-d) m :=
    contL.intervalIntegrable_of_Icc hmL
  have intR : IntervalIntegrable f volume m (m+d) :=
    contR.intervalIntegrable_of_Icc hmR
  have hbL := integral_mono_on hmL
    ((show Continuous (fun x : ℝ => f m+(g m+L)*(x-m)) by fun_prop).intervalIntegrable _ _)
    intL hl
  have hbR := integral_mono_on hmR
    ((show Continuous (fun x : ℝ => f m+(g m-R)*(x-m)) by fun_prop).intervalIntegrable _ _)
    intR hr
  rw [intervalIntegral_affine] at hbL hbR
  have hh := add_le_add hbL hbR
  rw [integral_add_adjacent_intervals intL intR] at hh
  linarith only [show
      f m*(m-(m-d))+(g m+L)/2*((m-m)^2-(m-d-m)^2) +
        (f m*(m+d-m)+(g m-R)/2*((m+d-m)^2-(m-m)^2)) =
      2*d*f m-(d^2/2)*(L+R) by ring, hh]

/-- Midpoint rule on a finite shifted lattice. A cumulative derivative
variation envelope pays the error once, not once per grid point. -/
theorem midpoint_grid_derivative_budget {f g V : ℝ → ℝ} {a h : ℝ} {n : ℕ} (hh : 0 ≤ h)
    (hf : ∀ x, HasDerivAt f (g x) x)
    (hV : ∀ x y, x ≤ y → |g y-g x| ≤ V y-V x) :
    h * (∑ i ∈ Finset.range n, f (a+(i:ℝ)*h+h/2)) ≤
      (∫ x in a..(a+(n:ℝ)*h), f x) + h^2/8*(V (a+(n:ℝ)*h)-V a) := by
  let A : ℕ → ℝ := fun i => a+(i:ℝ)*h
  have hcell (i : ℕ) : h*f (A i+h/2) ≤
      (∫ x in A i..A (i+1), f x) + (h^2/8)*(V (A (i+1))-V (A i)) := by
    let m := A i+h/2
    have hl : m-h/2 = A i := by dsimp [m]; ring
    have hr : m+h/2 = A (i+1) := by dsimp [m,A]; push_cast; ring
    have hL : ∀ x ∈ Icc (m-h/2) m, g x ≤ g m+(V m-V (m-h/2)) := by
      intro x hx
      have hmx := hV x m hx.2
      have hax := hV (m-h/2) x hx.1
      linarith [neg_le_abs (g m-g x),abs_nonneg (g x-g (m-h/2))]
    have hR : ∀ x ∈ Icc m (m+h/2), g m-(V (m+h/2)-V m) ≤ g x := by
      intro x hx
      have hmx := hV m x hx.1
      have hax := hV x (m+h/2) hx.2
      linarith [neg_le_abs (g x-g m),abs_nonneg (g (m+h/2)-g x)]
    have H := midpoint_cell_derivative_budget (show 0 ≤ h/2 by positivity)
      (fun x _ => hf x) hL hR
    rw [hl,hr,show 2*(h/2)=h by ring, show (h/2)^2/2=h^2/8 by ring,
      show (V m - V (A i)) + (V (A (i+1)) - V m) = V (A (i+1)) - V (A i) by ring] at H
    exact H
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  have he := Finset.sum_le_sum (fun i (_ : i ∈ Finset.range n) => hcell i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
     intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hc.intervalIntegrable _ _)] at he
  have Htel : (∑ i ∈ Finset.range n, (V (A (i+1))-V (A i))) = V (A n)-V (A 0) :=
    Finset.sum_range_sub (fun i => V (A i)) n
  rw [Htel] at he
  simpa [A] using he

/-- Variation budget for a derivative positive on its left monotone tail,
negative on its right monotone tail, and decreasing between its two turning points. -/
theorem three_piece_variation {g : ℝ → ℝ} {l r : ℝ} (hlr : l ≤ r)
    (hmL : MonotoneOn g (Iic l)) (ha : AntitoneOn g (Icc l r))
    (hmR : MonotoneOn g (Ici r))
    (hp : ∀ x ≤ l, 0 ≤ g x) (hn : ∀ x ≥ r, g x ≤ 0) :
    ∃ V : ℝ → ℝ, (∀ x y, x ≤ y → |g y - g x| ≤ V y - V x) ∧
      (∀ x y, V y-V x ≤ 2*(g l-g r)) := by
  let C : ℝ → ℝ := fun x => min (max x l) r
  have hC (x) : C x ∈ Icc l r :=
    ⟨le_min (le_max_right _ _) hlr, min_le_right _ _⟩
  have hrep (x) : g x = g (min x l) + g (C x) + g (max x r) - g l - g r := by
    by_cases hxl : x ≤ l
    · rw [min_eq_left hxl, max_eq_right (hxl.trans hlr)]
      simp [C,max_eq_right hxl,min_eq_left hlr]
      ring
    · by_cases hxr : x ≤ r
      · rw [min_eq_right (le_of_not_ge hxl), max_eq_right hxr]
        simp [C,max_eq_left (le_of_not_ge hxl),min_eq_left hxr]
        ring
      · rw [min_eq_right ((hlr.trans (le_of_not_ge hxr))),
          max_eq_left (le_of_not_ge hxr)]
        simp [C,max_eq_left (le_of_not_ge hxl),min_eq_right (le_of_not_ge hxr)]
        ring
  refine ⟨fun x => g (min x l) - g (C x) + g (max x r), ?_, ?_⟩
  · intro x y hxy
    have hL := hmL (min_le_right x l) (min_le_right y l) (min_le_min_right l hxy)
    have hM := ha (hC x) (hC y) (min_le_min_right r (max_le_max_right l hxy))
    have hR := hmR (le_max_right x r) (le_max_right y r) (max_le_max_right r hxy)
    rw [hrep x,hrep y]
    exact abs_le.2 ⟨by linarith,by linarith⟩
  · intro x y
    have hLx := hp _ (min_le_right x l)
    have hLy := hmL (min_le_right y l) (le_refl l) (min_le_right y l)
    have hMx := ha (show l ∈ Icc l r from ⟨le_rfl,hlr⟩) (hC x) (hC x).1
    have hMy := ha (hC y) (show r ∈ Icc l r from ⟨hlr,le_rfl⟩) (hC y).2
    have hRx := hmR (le_refl r) (le_max_right x r) (le_max_right x r)
    have hRy := hn _ (le_max_right y r)
    linarith

#print axioms three_piece_variation
#print axioms midpoint_cell_derivative_budget
#print axioms midpoint_grid_derivative_budget

open Real

noncomputable def normalGauss (b x : ℝ) : ℝ := exp (-(b*x^2/2))
noncomputable def normalGaussSlope (b x : ℝ) : ℝ := -b*x*normalGauss b x

private theorem normalGauss_hasDerivAt (b x : ℝ) :
    HasDerivAt (normalGauss b) (normalGaussSlope b x) x := by
  have h := (((hasDerivAt_id x).pow 2).const_mul b |>.div_const 2 |>.neg).exp
  convert h using 1
  · rfl
  · simp [normalGaussSlope,normalGauss,id_eq]
    ring

private theorem normalGaussSlope_hasDerivAt (b x : ℝ) :
    HasDerivAt (normalGaussSlope b) ((b*x^2-1)*b*normalGauss b x) x := by
  convert ((hasDerivAt_id x).const_mul (-b)).mul (normalGauss_hasDerivAt b x) using 1
  · rfl
  · simp [normalGaussSlope,id_eq]
    ring

/-- Kernel-checked centered Gaussian bound for any finite shifted lattice.
The grid spacing and the shift are arbitrary. -/
theorem gaussian_midpoint_grid {b h a : ℝ} {n : ℕ} (hb : 0 < b) (hh : 0 ≤ h) :
    h * (∑ i ∈ Finset.range n, normalGauss b (a+(i:ℝ)*h+h/2)) ≤
      sqrt (2*π/b) + h^2/2 * sqrt b := by
  let s := sqrt b
  have hs : 0 < s := Real.sqrt_pos.2 hb
  have hsb : s^2=b := sq_sqrt hb.le
  let R : ℝ := 1/s
  let L : ℝ := -R
  have hR : 0 < R := by dsimp [R]; positivity
  have hLR : L ≤ R := by dsimp [L]; linarith
  have hRs : R*s = 1 := div_mul_cancel₀ _ hs.ne'
  have hLs : L*s = -1 := by dsimp [L]; rw [neg_mul,hRs]
  have hsquare (x : ℝ) : (x*s)^2 = b*x^2 := by rw [mul_pow,hsb]; ring
  have hleft (x : ℝ) (hx : x ≤ L) : 1 ≤ b*x^2 := by
    have hh : x*s ≤ -1 := (mul_le_mul_of_nonneg_right hx hs.le).trans_eq hLs
    have hp : 0 ≤ (-x*s-1)*(-x*s+1) := mul_nonneg (by linarith) (by linarith)
    nlinarith only [hp,hsquare x]
  have hright (x : ℝ) (hx : R ≤ x) : 1 ≤ b*x^2 := by
    have hh : 1 ≤ x*s := hRs.symm.trans_le (mul_le_mul_of_nonneg_right hx hs.le)
    have hp : 0 ≤ (x*s-1)*(x*s+1) := mul_nonneg (by linarith) (by linarith)
    nlinarith only [hp,hsquare x]
  have hmiddle (x : ℝ) (hx : x ∈ Icc L R) : b*x^2 ≤ 1 := by
    have hlo : -1 ≤ x*s := hLs.symm.trans_le (mul_le_mul_of_nonneg_right hx.1 hs.le)
    have hhi : x*s ≤ 1 := (mul_le_mul_of_nonneg_right hx.2 hs.le).trans_eq hRs
    have hp : 0 ≤ (1-x*s)*(1+x*s) := mul_nonneg (by linarith) (by linarith)
    nlinarith only [hp,hsquare x]
  have hgD := normalGaussSlope_hasDerivAt b
  have hgDiff : Differentiable ℝ (normalGaussSlope b) := fun x => (hgD x).differentiableAt
  have hml : MonotoneOn (normalGaussSlope b) (Iic L) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic L) hgDiff.continuous.continuousOn hgDiff.differentiableOn
    intro x hx
    rw [(hgD x).deriv]
    exact mul_nonneg (mul_nonneg (sub_nonneg.2 (hleft x (show x ∈ Iic L from interior_subset hx))) hb.le)
      (exp_nonneg _)
  have hma : AntitoneOn (normalGaussSlope b) (Icc L R) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc L R) hgDiff.continuous.continuousOn hgDiff.differentiableOn
    intro x hx
    rw [(hgD x).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hmiddle x (interior_subset hx))) hb.le)
      (exp_nonneg _)
  have hmr : MonotoneOn (normalGaussSlope b) (Ici R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici R) hgDiff.continuous.continuousOn hgDiff.differentiableOn
    intro x hx
    rw [(hgD x).deriv]
    exact mul_nonneg (mul_nonneg (sub_nonneg.2 (hright x (show x ∈ Ici R from interior_subset hx))) hb.le)
      (exp_nonneg _)
  obtain ⟨V, hV, hbudget⟩ := three_piece_variation hLR hml hma hmr
    (fun x hx => mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hb.le) (by linarith [show L = -R from rfl]))
      (exp_nonneg _) )
    (fun x hx => mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hb.le) (hx.trans' hR.le)) (exp_nonneg _))
  have hRa : b*R = s := by calc
    b*R = s*(R*s) := by rw [← hsb]; ring
    _ = s := by rw [hRs,mul_one]
  have hRad : b*R^2 = 1 := by rw [← hsquare R,hRs]; norm_num
  have hgb : 2*(normalGaussSlope b L-normalGaussSlope b R) ≤ 4*s := by
    have H : exp (-(1/2:ℝ)) ≤ 1 := by simpa using Real.exp_le_exp.mpr (show -(1/2:ℝ) ≤ 0 by norm_num)
    have hL1 : b*L^2=1 := by dsimp [L]; simpa using hRad
    simp only [normalGaussSlope,normalGauss,hL1,hRad,L,neg_mul,mul_neg,neg_neg,hRa]
    nlinarith [mul_le_mul_of_nonneg_left H hs.le]
  have hinterval : (∫ x in a..(a+(n:ℝ)*h), normalGauss b x) ≤ sqrt (2*π/b) := by
    have hle : a ≤ a+(n:ℝ)*h := le_add_of_nonneg_right (by positivity)
    have hf : normalGauss b = (fun x => exp (-(b/2)*x^2)) := by
      funext x
      unfold normalGauss
      congr 1
      ring
    rw [intervalIntegral.integral_of_le hle, hf]
    have hwhole := (setIntegral_le_integral
      (integrable_exp_neg_mul_sq (show 0 < b/2 by positivity))
      (Filter.Eventually.of_forall fun x => exp_nonneg (-(b/2)*x^2)) :
      (∫ x in Ioc a (a+(n:ℝ)*h), exp (-(b/2)*x^2)) ≤ ∫ x : ℝ, exp (-(b/2)*x^2))
    rw [integral_gaussian, show π/(b/2)=2*π/b by ring] at hwhole
    exact hwhole
  have hgrid := midpoint_grid_derivative_budget (n:=n) (a:=a) hh (normalGauss_hasDerivAt b) hV
  have hlast := mul_le_mul_of_nonneg_left ((hbudget a (a+(n:ℝ)*h)).trans hgb)
    (show 0 ≤ h^2/8 by positivity)
  dsimp [s] at hlast
  linarith only [hgrid,hinterval,hlast,
    show h^2/8*(4*sqrt b) = h^2/2*sqrt b by ring]

/-- The classical normalization constant, in the rational enclosure used
by the scalar normal-regime budget. -/
theorem normalizing_constant_le : 1/sqrt (2*π) ≤ (2/5:ℝ) := by
  have hπ : (25/4:ℝ) ≤ 2*π := by linarith [Real.pi_gt_d20]
  have h := Real.sqrt_le_sqrt hπ
  have h25 : sqrt (25/4:ℝ) = 5/2 := by
    rw [show (25/4:ℝ)=(5/2)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [h25] at h
  apply (div_le_iff₀ (by positivity : 0 < sqrt (2*π))).2
  linarith

/-- The baseline lattice sum in the normalization of the IV.1 proof. -/
theorem gaussian_midpoint_grid_normalized {b h a : ℝ} {n : ℕ} (hb : 0 < b) (hh : 0 ≤ h) :
    sqrt b * (h * (∑ i ∈ Finset.range n, normalGauss b (a+(i:ℝ)*h+h/2))) /
      sqrt (2*π) ≤ 1 + b*h^2/5 := by
  have hπ : 0 < 2*π := by positivity
  have hπs := sqrt_pos.2 hπ
  have hsq : sqrt b * sqrt (2*π/b) = sqrt (2*π) := by
    rw [← Real.sqrt_mul hb.le]
    congr 1
    field_simp
  have hgrid := gaussian_midpoint_grid (n:=n) (a:=a) hb hh
  have hscaled := mul_le_mul_of_nonneg_left hgrid (sqrt_nonneg b)
  rw [mul_add, hsq, show sqrt b * (h^2/2 * sqrt b) = b*h^2/2 by
    calc
      sqrt b * (h^2/2 * sqrt b) = (sqrt b)^2*h^2/2 := by ring
      _ = _ := by rw [sq_sqrt hb.le]] at hscaled
  apply (div_le_iff₀ hπs).2
  have hnorm := (div_le_iff₀ hπs).1 normalizing_constant_le
  have hcoef := mul_le_mul_of_nonneg_left hnorm (show 0 ≤ b*h^2/2 by positivity)
  nlinarith only [hscaled,hcoef]

#print axioms gaussian_midpoint_grid
#print axioms gaussian_midpoint_grid_normalized

end AgrawalIV1
