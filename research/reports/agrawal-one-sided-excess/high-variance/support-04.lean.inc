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




end AgrawalIV1


open Set MeasureTheory intervalIntegral

namespace AgrawalIV1

/-- A function that increases to a mode and decreases beyond it is at least
the lesser endpoint value throughout each interval. -/
theorem between_le_of_unimodal {f : ℝ → ℝ} {m : ℝ}
    (hL : MonotoneOn f (Iic m)) (hR : AntitoneOn f (Ici m))
    {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
    min (f x) (f z) ≤ f y := by
  by_cases h : y ≤ m
  · exact (min_le_left _ _).trans (hL (hxy.trans h) h hxy)
  · have hr := le_of_not_ge h
    exact (min_le_right _ _).trans (hR hr (hr.trans hyz) hyz)

/-- A shifted finite lattice of a quasi-concave function is bounded by
one sampled peak plus the integral between the first and last samples. -/
theorem quasiConcave_lattice {f : ℝ → ℝ} {a h : ℝ} (hh : 0 ≤ h)
    (hf : Continuous f) (hq : ∀ ⦃x y z⦄, x ≤ y → y ≤ z → min (f x) (f z) ≤ f y)
    (n : ℕ) :
    ∃ j ≤ n, h * (∑ i ∈ Finset.range (n+1), f (a+(i:ℝ)*h)) ≤
      h * f (a+(j:ℝ)*h) + ∫ x in a..(a+(n:ℝ)*h), f x := by
  let X : ℕ → ℝ := fun i => a+(i:ℝ)*h
  have hX0 : X 0 = a := by simp [X]
  have hX : Monotone X := fun i j hij => by
    dsimp [X]
    have hreal : (i:ℝ) ≤ (j:ℝ) := by exact_mod_cast hij
    exact add_le_add_right (mul_le_mul_of_nonneg_right hreal hh) a
  change ∃ j ≤ n, h * (∑ i ∈ Finset.range (n+1), f (X i)) ≤
    h * f (X j) + ∫ x in a..X n, f x
  induction n with
  | zero => exact ⟨0,le_rfl,by simp [hX0]⟩
  | succ n ih =>
    obtain ⟨j,hj,hs⟩ := ih
    have hAdj : X n ≤ X (n+1) := hX (Nat.le_succ _)
    have hMin (x) (hx : x ∈ Icc (X n) (X (n+1))) :
        min (f (X j)) (f (X (n+1))) ≤ f x :=
      hq ((hX hj).trans hx.1) hx.2
    have hI := integral_mono_on (μ:=volume) hAdj (continuous_const.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _) hMin
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show X (n+1)-X n=h by dsimp [X]; push_cast; ring] at hI
    have hJoin := integral_add_adjacent_intervals (μ:=volume)
      (hf.intervalIntegrable a (X n)) (hf.intervalIntegrable (X n) (X (n+1)))
    have hSum : h*(∑ i ∈ Finset.range (n+1+1), f (X i)) ≤
        h*max (f (X j)) (f (X (n+1))) + ∫ x in a..X (n+1), f x := by
      rw [Finset.sum_range_succ,mul_add]
      have hpair : h*f (X j)+h*f (X (n+1)) =
          h*max (f (X j)) (f (X (n+1)))+h*min (f (X j)) (f (X (n+1))) := by
        by_cases hj' : f (X j) ≤ f (X (n+1))
        · rw [max_eq_right hj',min_eq_left hj']; ring
        · rw [max_eq_left (le_of_not_ge hj'),min_eq_right (le_of_not_ge hj')]
      linarith only [hs,hI,hJoin,hpair]
    by_cases hj' : f (X j) ≤ f (X (n+1))
    · exact ⟨n+1,le_rfl,by simpa only [max_eq_right hj'] using hSum⟩
    · exact ⟨j,hj.trans (Nat.le_succ _),by simpa only [max_eq_left (le_of_not_ge hj')] using hSum⟩

/-- Integral-plus-peak bound on a shifted finite lattice of a nonnegative
integrable unimodal function, including spacing zero and a single node. -/
theorem unimodal_lattice {f : ℝ → ℝ} {a h mode peak : ℝ}
    (hh : 0 ≤ h) (hC : Continuous f) (hI : Integrable f)
    (hN : ∀ x, 0 ≤ f x) (hP : ∀ x, f x ≤ peak)
    (hmL : MonotoneOn f (Iic mode)) (hmR : AntitoneOn f (Ici mode)) (n : ℕ) :
    h*(∑ i ∈ Finset.range (n+1), f (a+(i:ℝ)*h)) ≤ h*peak + ∫ x : ℝ, f x := by
  obtain ⟨j,hj,H⟩ := quasiConcave_lattice hh hC
    (fun _ _ _ hxy hyz => between_le_of_unimodal hmL hmR hxy hyz) n
  have ha : a ≤ a+(n:ℝ)*h := le_add_of_nonneg_right (by positivity)
  have hJ : (∫ x in a..(a+(n:ℝ)*h), f x) ≤ ∫ x : ℝ, f x := by
    rw [integral_of_le ha]
    exact setIntegral_le_integral hI (Filter.Eventually.of_forall hN)
  exact H.trans (add_le_add (mul_le_mul_of_nonneg_left (hP _) hh) hJ)




end AgrawalIV1


open Real Set MeasureTheory intervalIntegral

namespace AgrawalIV1

noncomputable def gaussianMoment (j : ℕ) (c x : ℝ) : ℝ :=
  x^j * exp (-c*x^2)

noncomputable def positiveGaussianMoment (j : ℕ) (c x : ℝ) : ℝ :=
  gaussianMoment j c (max 0 x)

private theorem gaussianExp_hasDerivAt (c x : ℝ) :
    HasDerivAt (fun v => exp (-c*v^2)) ((-2*c*x)*exp (-c*x^2)) x := by
  convert (((hasDerivAt_id x).pow 2).const_mul (-c)).exp using 1
  · rfl
  · simp [id_eq]
    ring

private theorem gaussianMoment_hasDerivAt (j : ℕ) (c x : ℝ) :
    HasDerivAt (gaussianMoment (j+1) c)
      (x^j*((j:ℝ)+1-2*c*x^2)*exp (-c*x^2)) x := by
  convert (((hasDerivAt_id x).pow (j+1)).mul (gaussianExp_hasDerivAt c x)) using 1
  · rfl
  · simp [id_eq, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

/-- The truncated polynomial Gaussian rises to its unique positive mode,
then falls; the proof also identifies its exact peak. -/
theorem positiveGaussianMoment_shape (j : ℕ) {c : ℝ} (hc : 0 < c) :
    let m := sqrt (((j:ℝ)+1)/(2*c))
    MonotoneOn (positiveGaussianMoment (j+1) c) (Iic m) ∧
      AntitoneOn (positiveGaussianMoment (j+1) c) (Ici m) ∧
      (∀ x, positiveGaussianMoment (j+1) c x ≤ m^(j+1)*exp (-((j:ℝ)+1)/2)) := by
  let m := sqrt (((j:ℝ)+1)/(2*c))
  have hm0 : 0 ≤ m := sqrt_nonneg _
  have hm2 : m^2 = ((j:ℝ)+1)/(2*c) := sq_sqrt (by positivity)
  have hEq : 2*c*m^2 = (j:ℝ)+1 := by rw [hm2]; field_simp
  have hD := gaussianMoment_hasDerivAt j c
  have hDiff : Differentiable ℝ (gaussianMoment (j+1) c) := fun x => (hD x).differentiableAt
  have hmon : MonotoneOn (gaussianMoment (j+1) c) (Icc 0 m) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 m)
      hDiff.continuous.continuousOn hDiff.differentiableOn
    intro x hx
    have h := show x ∈ Icc 0 m from interior_subset hx
    have hp : x^2 ≤ m^2 := pow_le_pow_left₀ h.1 h.2 _
    have hd : 0 ≤ (j:ℝ)+1-2*c*x^2 := by
      linarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*c by positivity)]
    rw [(hD x).deriv]
    exact mul_nonneg (mul_nonneg (pow_nonneg h.1 _) hd) (exp_nonneg _)
  have hanti : AntitoneOn (gaussianMoment (j+1) c) (Ici m) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici m)
      hDiff.continuous.continuousOn hDiff.differentiableOn
    intro x hx
    have h : m ≤ x := show x ∈ Ici m from interior_subset hx
    have hp : m^2 ≤ x^2 := pow_le_pow_left₀ hm0 h _
    have hd : (j:ℝ)+1-2*c*x^2 ≤ 0 := by
      linarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*c by positivity)]
    rw [(hD x).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (hm0.trans h) _) hd) (exp_nonneg _)
  have hL : MonotoneOn (positiveGaussianMoment (j+1) c) (Iic m) := by
    intro x hx y hy hxy
    exact hmon ⟨le_max_left _ _,max_le hm0 hx⟩ ⟨le_max_left _ _,max_le hm0 hy⟩
      (max_le_max_left 0 hxy)
  have hR : AntitoneOn (positiveGaussianMoment (j+1) c) (Ici m) := by
    intro x hx y hy hxy
    simpa [positiveGaussianMoment,max_eq_right (hm0.trans hx),max_eq_right (hm0.trans hy)]
      using hanti hx hy hxy
  refine ⟨hL,hR,?_⟩
  intro x
  have hpk : positiveGaussianMoment (j+1) c m =
      m^(j+1)*exp (-((j:ℝ)+1)/2) := by
    unfold positiveGaussianMoment gaussianMoment
    rw [max_eq_right hm0, show -c*m^2 = -((j:ℝ)+1)/2 by linarith]
  rw [← hpk]
  rcases le_total x m with h | h
  · exact hL h (mem_Iic.mpr le_rfl) h
  · exact hR (mem_Ici.mpr le_rfl) h h

theorem positiveGaussianMoment_continuous (j : ℕ) (c : ℝ) :
    Continuous (positiveGaussianMoment j c) := by
  unfold positiveGaussianMoment gaussianMoment
  fun_prop

theorem positiveGaussianMoment_nonneg (j : ℕ) (c x : ℝ) :
    0 ≤ positiveGaussianMoment j c x := by
  unfold positiveGaussianMoment gaussianMoment
  exact mul_nonneg (pow_nonneg (le_max_left _ _) _) (exp_nonneg _)

private theorem positiveMoment_interval_zero {j : ℕ} {c a b : ℝ} (hab : a ≤ b)
    (hb : b ≤ 0) : (∫ x in a..b, positiveGaussianMoment (j+1) c x) = 0 := by
  have h : (∫ x in a..b, positiveGaussianMoment (j+1) c x) = ∫ _x in a..b, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab] at hx
    simp [positiveGaussianMoment,gaussianMoment,max_eq_left (hx.2.trans hb)]
  simpa using h

private theorem positiveMoment_interval_of_primitive {j : ℕ} {c a b M : ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M) {F : ℝ → ℝ}
    (hD : ∀ x, HasDerivAt F (gaussianMoment (j+1) c x) x)
    (hF : ∀ x ≥ 0, F x ≤ 0) (hF0 : F 0 = -M) :
    (∫ x in a..b, positiveGaussianMoment (j+1) c x) ≤ M := by
  by_cases hb : b ≤ 0
  · rw [positiveMoment_interval_zero hab hb]
    exact hM
  have hb0 : 0 ≤ b := le_of_lt (lt_of_not_ge hb)
  have hcont := positiveGaussianMoment_continuous (j+1) c
  have hpos (x : ℝ) := positiveGaussianMoment_nonneg (j+1) c x
  have H : (∫ x in 0..b, positiveGaussianMoment (j+1) c x) ≤ M := by
    have hcongr : (∫ x in 0..b, positiveGaussianMoment (j+1) c x) =
        ∫ x in 0..b, gaussianMoment (j+1) c x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hb0] at hx
      simp [positiveGaussianMoment,max_eq_right hx.1]
    rw [hcongr,integral_eq_sub_of_hasDerivAt (fun x _ => hD x)
      ((show Continuous (gaussianMoment (j+1) c) by unfold gaussianMoment; fun_prop).intervalIntegrable _ _),
      hF0]
    linarith [hF b hb0]
  rcases le_total a 0 with ha | ha
  · have h := integral_add_adjacent_intervals (μ:=volume)
      (hcont.intervalIntegrable a 0) (hcont.intervalIntegrable 0 b)
    rw [positiveMoment_interval_zero ha le_rfl,zero_add] at h
    rw [← h]
    exact H
  · have h := integral_add_adjacent_intervals (μ:=volume)
      (hcont.intervalIntegrable 0 a) (hcont.intervalIntegrable a b)
    have hnon : 0 ≤ ∫ x in 0..a, positiveGaussianMoment (j+1) c x :=
      intervalIntegral.integral_nonneg ha (fun x _ => hpos x)
    linarith only [h,H,hnon]

/-- First moment bound on every oriented interval with ordered endpoints. -/
theorem positiveMoment_one_integral_le {c a b : ℝ} (hc : 0 < c) (hab : a ≤ b) :
    (∫ x in a..b, positiveGaussianMoment 1 c x) ≤ 1/(2*c) := by
  let F : ℝ → ℝ := fun x => -exp (-c*x^2)/(2*c)
  apply positiveMoment_interval_of_primitive (j:=0) hab (by positivity) (F:=F)
  · intro x
    convert ((gaussianExp_hasDerivAt c x).neg.div_const (2*c)) using 1
    simp [gaussianMoment]
    field_simp
    <;> ring
  · intro x hx
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (exp_nonneg _)) (by positivity)
  · simp [F,neg_div]

/-- Third moment bound on every oriented interval with ordered endpoints. -/
theorem positiveMoment_three_integral_le {c a b : ℝ} (hc : 0 < c) (hab : a ≤ b) :
    (∫ x in a..b, positiveGaussianMoment 3 c x) ≤ 1/(2*c^2) := by
  let F : ℝ → ℝ := fun x => -(1+c*x^2)*exp (-c*x^2)/(2*c^2)
  apply positiveMoment_interval_of_primitive (j:=2) hab (by positivity) (F:=F)
  · intro x
    have hp := (((hasDerivAt_id x).pow 2).const_mul c).const_add 1
    convert (hp.neg.mul (gaussianExp_hasDerivAt c x)).div_const (2*c^2) using 1
    · rfl
    · simp [gaussianMoment,id_eq]
      field_simp
      <;> ring
  · intro x hx
    have hn : 0 ≤ 1+c*x^2 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn) (exp_nonneg _)) (by positivity)
  · simp [F,neg_div]

private theorem sqrt_rate_mode {b c j : ℝ} (hb : 0 < b) (hc : 0 < c) :
    sqrt b * sqrt (j/(b*c)) = sqrt (j/c) := by
  rw [← sqrt_mul hb.le]
  congr 1
  field_simp

/-- Peak constants in the normal-regime proof, with the scale sqrt(b) extracted. -/
theorem normalCorrection_peak_one {b : ℝ} (hb : 0 < b) (x : ℝ) :
    sqrt b * positiveGaussianMoment 1 (b/2) x ≤ 1 := by
  have h := (positiveGaussianMoment_shape 0 (c:=b/2) (by positivity)).2.2 x
  simp only [Nat.cast_zero, zero_add, pow_one] at h
  refine (mul_le_mul_of_nonneg_left h (sqrt_nonneg b)).trans ?_
  rw [← mul_assoc, show 2*(b/2) = b*1 by ring,
    sqrt_rate_mode hb (by norm_num : (0:ℝ) < 1)]
  simp only [div_one, sqrt_one, one_mul]
  exact exp_le_one_iff.mpr (by norm_num)

theorem normalCorrection_peak_linear {b : ℝ} (hb : 0 < b) (x : ℝ) :
    (1/12)*sqrt b * positiveGaussianMoment 1 (3*b/8) x ≤ 1/6 := by
  have h := (positiveGaussianMoment_shape 0 (c:=3*b/8) (by positivity)).2.2 x
  simp only [Nat.cast_zero, zero_add, pow_one] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (1/12)*sqrt b)).trans ?_
  rw [show 2*(3*b/8) = b*(3/4) by ring]
  rw [show (1/12)*sqrt b*(sqrt (1/(b*(3/4)))*exp (-1/2)) =
    (1/12)*(sqrt b*sqrt (1/(b*(3/4))))*exp (-1/2) by ring,
    sqrt_rate_mode hb (by norm_num : (0:ℝ) < 3/4)]
  have hs : sqrt (1/(3/4):ℝ) ≤ 2 := by
    rw [← Real.sqrt_sq (show 0 ≤ (2:ℝ) by norm_num)]
    exact sqrt_le_sqrt (by norm_num)
  have he : exp (-(1:ℝ)/2) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
  nlinarith [mul_le_mul hs he (exp_nonneg _) (show 0 ≤ (2:ℝ) by norm_num)]

theorem normalCorrection_peak_cubic {b : ℝ} (hb : 0 < b) (x : ℝ) :
    (b/2)*sqrt b * positiveGaussianMoment 3 (3*b/8) x ≤ 1 := by
  have h := (positiveGaussianMoment_shape 2 (c:=3*b/8) (by positivity)).2.2 x
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd, Nat.cast_add, Nat.cast_one] at h
  let m := sqrt (3/(2*(3*b/8)))
  have hm : sqrt b*m = 2 := by
    dsimp [m]
    rw [show 2*(3*b/8)=b*(3/4) by ring,
      sqrt_rate_mode hb (by norm_num : (0:ℝ) < 3/4)]
    rw [show (3/(3/4):ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have hsc : (b/2)*sqrt b*m^3 = 4 := by
    calc
      (b/2)*sqrt b*m^3 = (sqrt b*m)^3/2 := by
        rw [show (sqrt b*m)^3 = (sqrt b)^2*sqrt b*m^3 by ring,
          sq_sqrt hb.le]
        ring
      _ = _ := by rw [hm]; norm_num
  have hExp : 4 ≤ exp (3/2:ℝ) := by
    have hE := Real.sum_le_exp_of_nonneg (show 0 ≤ (3/2:ℝ) by norm_num) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at hE
    linarith
  have he : exp (-(3/2:ℝ)) ≤ 1/4 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) hExp
  have h' : positiveGaussianMoment 3 (3*b/8) x ≤ m^3 * exp (-(3/2:ℝ)) := by
    simpa [m, show -(2+1:ℝ)/2= -(3/2) by norm_num] using h
  have h'' := mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ b/2*sqrt b)
  rw [← mul_assoc,hsc] at h''
  linarith

/-- Reflecting a finite uniform grid only changes its initial node. -/
theorem reflected_lattice_sum (f : ℝ → ℝ) (a h : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), f (-(a+(i:ℝ)*h))) =
      ∑ i ∈ Finset.range (n+1), f (-a-(n:ℝ)*h+(i:ℝ)*h) := by
  calc
    _ = ∑ i ∈ Finset.range (n+1), f (-(a+(((n+1-1-i):ℕ):ℝ)*h)) :=
      (Finset.sum_range_reflect (fun i => f (-(a+(i:ℝ)*h))) (n+1)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      have hle : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
      rw [Nat.add_sub_cancel, Nat.cast_sub hle]
      congr 1
      ring

private theorem correction_lattice_of_primitive {j : ℕ} {b c a h coeff peak I : ℝ}
    (_hb : 0 < b) (hc : 0 < c) (hh : 0 ≤ h) (hcoeff : 0 ≤ coeff) (n : ℕ)
    (hpk : ∀ x, coeff*sqrt b*positiveGaussianMoment (j+1) c x ≤ peak)
    (hI : ∀ u v, u ≤ v → (∫ x in u..v, positiveGaussianMoment (j+1) c x) ≤ I) :
    coeff*sqrt b * (h*(∑ i ∈ Finset.range (n+1), positiveGaussianMoment (j+1) c (a+(i:ℝ)*h))) ≤
      h*peak + coeff*sqrt b*I := by
  obtain ⟨hL,hR,_⟩ := positiveGaussianMoment_shape j hc
  obtain ⟨k,_,H⟩ := quasiConcave_lattice hh (positiveGaussianMoment_continuous _ _)
    (fun _ _ _ hxy hyz => between_le_of_unimodal hL hR hxy hyz) n
  have hi := hI a (a+(n:ℝ)*h) (by
    exact le_add_of_nonneg_right (by positivity))
  have hC : 0 ≤ coeff*sqrt b := by positivity
  calc
    _ ≤ coeff*sqrt b * (h*positiveGaussianMoment (j+1) c (a+(k:ℝ)*h) + I) :=
      mul_le_mul_of_nonneg_left (H.trans (add_le_add_right hi _)) hC
    _ = h*(coeff*sqrt b*positiveGaussianMoment (j+1) c (a+(k:ℝ)*h)) + coeff*sqrt b*I :=
      by ring
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left (hpk _) hh) _

/-- The sum of all three scaled local corrections on the signed standardized grid. -/
theorem normalCorrection_lattice {b a h : ℝ} {n : ℕ} (hb : 0 < b) (hh : 0 ≤ h) :
    sqrt b * (h * (∑ i ∈ Finset.range (n+1),
      (positiveGaussianMoment 1 (b/2) (-(a+(i:ℝ)*h)) +
      (1/12)*positiveGaussianMoment 1 (3*b/8) (a+(i:ℝ)*h) +
      (b/2)*positiveGaussianMoment 3 (3*b/8) (a+(i:ℝ)*h)))) ≤
      (26/9)/sqrt b + (13/6)*h := by
  have h1 := correction_lattice_of_primitive (j:=0) (a := -a-(n:ℝ)*h)
    (coeff:=1) (peak:=1) (I:=1/(2*(b/2))) hb (show 0 < b/2 by positivity)
    hh (by norm_num) n (by simpa using normalCorrection_peak_one hb)
    (fun u v huv => positiveMoment_one_integral_le (by positivity) huv)
  simp only [one_mul] at h1
  rw [← reflected_lattice_sum _ a h n] at h1
  have h2 := correction_lattice_of_primitive (j:=0) (a:=a)
    (coeff:=1/12) (peak:=1/6) (I:=1/(2*(3*b/8))) hb (show 0 < 3*b/8 by positivity)
    hh (by norm_num) n (normalCorrection_peak_linear hb)
    (fun u v huv => positiveMoment_one_integral_le (by positivity) huv)
  have h3 := correction_lattice_of_primitive (j:=2) (a:=a)
    (coeff:=b/2) (peak:=1) (I:=1/(2*(3*b/8)^2)) hb (show 0 < 3*b/8 by positivity)
    hh (by positivity) n (normalCorrection_peak_cubic hb)
    (fun u v huv => positiveMoment_three_integral_le (by positivity) huv)
  repeat rw [Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hsq := sq_sqrt hb.le
  have hs := sqrt_pos.mpr hb
  have he : sqrt b*(1/(2*(b/2))) +
       (1/12)*sqrt b*(1/(2*(3*b/8))) +
       (b/2)*sqrt b*(1/(2*(3*b/8)^2)) = (26/9)/sqrt b := by
    generalize sqrt b = S at hs hsq ⊢
    rw [← hsq]
    field_simp [hs.ne']
    <;> ring
  linarith only [h1,h2,h3,he]








end AgrawalIV1

namespace AgrawalIV1

open Real Set

private theorem normalKL_continuous {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    Continuous (fun u => normalKL u p) := by
  have h : (fun u => normalKL u p) =
      fun u => p*((u/p)*log (u/p)) + (1-p)*(((1-u)/(1-p))*log ((1-u)/(1-p))) := by
    funext u
    unfold normalKL
    have hp' : p ≠ 0 := hp.ne'
    have hq' : 1-p ≠ 0 := (sub_pos.mpr hp1).ne'
    field_simp
  rw [h]
  exact ((continuous_mul_log.comp (continuous_id.div_const p)).const_mul p).add
    ((continuous_mul_log.comp ((continuous_const.sub continuous_id).div_const (1-p))).const_mul (1-p))

private theorem normalKL_on_left {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    AntitoneOn (fun u => normalKL u p) (Icc 0 p) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 p) (normalKL_continuous hp hp1).continuousOn
  · intro u hu
    rw [interior_Icc] at hu
    exact (normalKL_hasDerivAt hu.1 (hu.2.trans hp1) hp hp1).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Icc] at hu
    rw [(normalKL_hasDerivAt hu.1 (hu.2.trans hp1) hp hp1).deriv]
    unfold normalSlope
    have h1 : u/p ≤ 1 := (div_le_one hp).2 hu.2.le
    have h2 : 1 ≤ (1-u)/(1-p) := (le_div_iff₀ (sub_pos.mpr hp1)).2 (by linarith [hu.2])
    exact sub_nonpos.mpr ((log_nonpos (div_nonneg hu.1.le hp.le) h1).trans (log_nonneg h2))

private theorem normalKL_on_right {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    MonotoneOn (fun u => normalKL u p) (Icc p 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc p 1) (normalKL_continuous hp hp1).continuousOn
  · intro u hu
    rw [interior_Icc] at hu
    exact (normalKL_hasDerivAt (hp.trans hu.1) hu.2 hp hp1).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Icc] at hu
    rw [(normalKL_hasDerivAt (hp.trans hu.1) hu.2 hp hp1).deriv]
    unfold normalSlope
    have h1 : 1 ≤ u/p := (le_div_iff₀ hp).2 (by simpa using hu.1.le)
    have h2 : (1-u)/(1-p) ≤ 1 := (div_le_one (sub_pos.mpr hp1)).2 (by linarith [hu.1])
    exact sub_nonneg.mpr ((log_nonpos (div_nonneg (sub_pos.mpr hu.2).le
      (sub_pos.mpr hp1).le) h2).trans (log_nonneg h1))

/-- Beyond the normal window, including the zero and one endpoints,
the Bernoulli KL deviance is large enough for the Chernoff tail argument. -/
theorem normalKL_outside_window {u p : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (haway : p*(1-p)/3 ≤ |u-p|) :
    p*(1-p)/24 ≤ normalKL u p := by
  have hp1 : p < 1 := by linarith
  have hv : 0 < p*(1-p) := mul_pos hp (sub_pos.mpr hp1)
  rcases le_total u p with hul | hur
  · have hu0 : u-p ≤ 0 := sub_nonpos.mpr hul
    rw [abs_of_nonpos hu0] at haway
    have ha : u ≤ p-p*(1-p)*(1/3) := by linarith
    have h := normalKL_window_left hp hp' (show 0 ≤ (1/3:ℝ) by norm_num) le_rfl
    have hm := normalKL_on_left hp hp1
      (show u ∈ Icc 0 p from ⟨hu,hul⟩)
      (show p-p*(1-p)*(1/3) ∈ Icc 0 p from
        ⟨hu.trans ha, sub_le_self _ (by positivity)⟩) ha
    apply le_trans _ (h.trans hm)
    calc
      p*(1-p)/24 ≤ p*(1-p)/18 := by linarith
      _ = (p*(1-p)*(1/3))^2/(2*p*(1-p)) := by
        field_simp [hp.ne', (sub_pos.mpr hp1).ne']
        <;> ring
  · rw [abs_of_nonneg (sub_nonneg.mpr hur)] at haway
    have ha : p+p*(1-p)*(1/3) ≤ u := by linarith
    have h := normalKL_window_right hp hp' (show 0 ≤ (1/3:ℝ) by norm_num) le_rfl
    have hm := normalKL_on_right hp hp1
      (show p+p*(1-p)*(1/3) ∈ Icc p 1 from
        ⟨le_add_of_nonneg_right (by positivity), ha.trans hu'⟩)
      (show u ∈ Icc p 1 from ⟨hur,hu'⟩) ha
    apply le_trans _ (h.trans hm)
    apply le_of_eq
    field_simp [hp.ne', (sub_pos.mpr hp1).ne']
    <;> ring


end AgrawalIV1


open Real

namespace AgrawalIV1

/-- Scalar error after the local Gaussian estimate and the outside-window Chernoff bound. -/
noncomputable def normalError (s a c d : ℝ) : ℝ :=
  (c * sqrt a + d * a) / (10 * s ^ 2) + (52 / 45) / (s * sqrt a) +
    13 / (15 * s ^ 2) + 2 * exp (-(a * s ^ 2 / 24)) / sqrt a

private theorem expNeg_le_pow (z : ℝ) (hz : 0 ≤ z) :
    exp (-z) ≤ 1 / (1 + z / 32) ^ 32 := by
  have hbase : 0 < 1 + z / 32 := by linarith
  have hp : (1 + z / 32) ^ 32 ≤ (exp (z / 32)) ^ 32 :=
    pow_le_pow_left₀ hbase.le (by linarith [Real.add_one_le_exp (z / 32)]) _
  have he : (exp (z / 32)) ^ 32 = exp z := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he] at hp
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (pow_pos hbase _) hp

private theorem normalBox {s s0 a l h L U c d m : ℝ}
    (hs : s0 ≤ s) (hs0 : 0 < s0) (hm : 0 ≤ m) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hlo : l ≤ a) (hhi : a ≤ h) (hL : 0 < L) (hU : 0 ≤ U)
    (hL2 : L ^ 2 ≤ l) (hU2 : h ≤ U ^ 2)
    (hb : (c * U + d * h) / (10 * s0 ^ 2) + (52 / 45) / (s0 * L) +
      13 / (15 * s0 ^ 2) + 2 * (1 / (1 + (l * s0 ^ 2 / 24) / 32) ^ 32) / L
        ≤ m * (1 - U)) : normalError s a c d ≤ m * (1 - sqrt a) := by
  have hl : 0 < l := (sq_pos_of_pos hL).trans_le hL2
  have ha := hl.trans_le hlo
  have hsa : 0 < s := hs0.trans_le hs
  have hlower : L ≤ sqrt a := by
    nlinarith [Real.sq_sqrt ha.le, Real.sqrt_nonneg a, hL2.trans hlo]
  have hupper : sqrt a ≤ U := by
    nlinarith [Real.sq_sqrt ha.le, Real.sqrt_nonneg a, hhi.trans hU2]
  have hp : s0 ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hs0.le hs _
  have hss : 0 < sqrt a := hL.trans_le hlower
  have hgauss : (c * sqrt a + d * a) / (10 * s ^ 2) ≤
      (c * U + d * h) / (10 * s0 ^ 2) := by
    apply (div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hupper hc)
        (mul_le_mul_of_nonneg_left hhi hd)) (by positivity)).trans
    exact div_le_div_of_nonneg_left
      (add_nonneg (mul_nonneg hc hU) (mul_nonneg hd (ha.le.trans hhi)))
      (by positivity) (mul_le_mul_of_nonneg_left hp (by norm_num))
  have hcorr : (52 / 45) / (s * sqrt a) ≤ (52 / 45) / (s0 * L) :=
    div_le_div_of_nonneg_left (by norm_num) (mul_pos hs0 hL)
      (mul_le_mul hs hlower hL.le hsa.le)
  have hpeak : (13 : ℝ) / (15 * s ^ 2) ≤ 13 / (15 * s0 ^ 2) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left hp (by norm_num))
  have hz : 0 ≤ l * s0 ^ 2 / 24 := by positivity
  have hzle : l * s0 ^ 2 / 24 ≤ a * s ^ 2 / 24 := by
    exact div_le_div_of_nonneg_right (mul_le_mul hlo hp (sq_nonneg _) ha.le) (by norm_num)
  have hexp := (Real.exp_le_exp.mpr (neg_le_neg hzle)).trans (expNeg_le_pow _ hz)
  have htail : 2 * exp (-(a * s ^ 2 / 24)) / sqrt a ≤
      2 * (1 / (1 + (l * s0 ^ 2 / 24) / 32) ^ 32) / L := by
    apply (div_le_div_of_nonneg_left (by positivity) hL hlower).trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by norm_num)) hL.le
  have hm' : m * (1 - U) ≤ m * (1 - sqrt a) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left hupper 1) hm
  exact (add_le_add (add_le_add (add_le_add hgauss hcorr) hpeak) htail).trans (hb.trans hm')

set_option maxHeartbeats 1600000

/-- The normal-regime scalar budget, uniformly for all real standard deviations in this range. -/
theorem normal_budget_two_sided {s a : ℝ} (hs : 20 ≤ s) (ha : 1/6 ≤ a) (hb : a ≤ 7/8) :
    normalError s a 0 2 ≤ (1) * (1 - sqrt a) := by
  have box {l h L U : ℝ} (hl : l ≤ a) (hh : a ≤ h) (hL : 0 < L) (hU : 0 ≤ U)
      (hL2 : L ^ 2 ≤ l) (hU2 : h ≤ U ^ 2)
      (hc : (0 * U + 2 * h) / (10 * (20:ℝ) ^ 2) + (52 / 45) / (20 * L) +
        13 / (15 * (20:ℝ) ^ 2) + 2 * (1 / (1+(l * (20:ℝ) ^ 2 / 24) / 32)^32) / L ≤ (1) * (1-U)) :=
    normalBox hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl hh hL hU hL2 hU2 hc
  by_cases h0 : a ≤ 49/192
  · exact box (L := 5103/12500) (U := 50519/100000) ha h0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h1 : a ≤ 11/32
  · exact box (L := 25259/50000) (U := 58631/100000) (lt_of_not_ge h0).le h1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h2 : a ≤ 25/48
  · exact box (L := 5863/10000) (U := 72169/100000) (lt_of_not_ge h1).le h2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h3 : a ≤ 67/96
  · exact box (L := 9021/12500) (U := 41771/50000) (lt_of_not_ge h2).le h3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h4 : a ≤ 151/192
  · exact box (L := 83541/100000) (U := 88683/100000) (lt_of_not_ge h3).le h4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h5 : a ≤ 319/384
  · exact box (L := 44341/50000) (U := 18229/20000) (lt_of_not_ge h4).le h5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h6 : a ≤ 655/768
  · exact box (L := 11393/12500) (U := 92351/100000) (lt_of_not_ge h5).le h6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h7 : a ≤ 1327/1536
  · exact box (L := 1847/2000) (U := 23237/25000) (lt_of_not_ge h6).le h7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h8 : a ≤ 2671/3072
  · exact box (L := 92947/100000) (U := 46623/50000) (lt_of_not_ge h7).le h8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h9 : a ≤ 5359/6144
  · exact box (L := 18649/20000) (U := 46697/50000) (lt_of_not_ge h8).le h9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact box (L := 93393/100000) (U := 46771/50000) (lt_of_not_ge h9).le hb
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The normal-regime scalar budget, uniformly for all real standard deviations in this range. -/
theorem normal_budget_one_sided {s a : ℝ} (hs : 65 ≤ s) (ha : 1/37 ≤ a) (hb : a ≤ 7/8) :
    normalError s a 1 1 ≤ (1/2) * (1 - sqrt a) := by
  have box {l h L U : ℝ} (hl : l ≤ a) (hh : a ≤ h) (hL : 0 < L) (hU : 0 ≤ U)
      (hL2 : L ^ 2 ≤ l) (hU2 : h ≤ U ^ 2)
      (hc : (1 * U + 1 * h) / (10 * (65:ℝ) ^ 2) + (52 / 45) / (65 * L) +
        13 / (15 * (65:ℝ) ^ 2) + 2 * (1 / (1+(l * (65:ℝ) ^ 2 / 24) / 32)^32) / L ≤ (1/2) * (1-U)) :=
    normalBox hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl hh hL hU hL2 hU2 hc
  by_cases h0 : a ≤ 283/1184
  · exact box (L := 16439/100000) (U := 4889/10000) ha h0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h1 : a ≤ 267/592
  · exact box (L := 48889/100000) (U := 33579/50000) (lt_of_not_ge h0).le h1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact box (L := 67157/100000) (U := 46771/50000) (lt_of_not_ge h1).le hb
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)




end AgrawalIV1

namespace AgrawalIV1

open Real BinomialAngularKL BigOperators

noncomputable def normalAllEnvelope (b h t : ℝ) : ℝ :=
  normalGauss b t + h*(positiveGaussianMoment 1 (b/2) (-t) +
    (1/12)*positiveGaussianMoment 1 (3*b/8) t + (b/2)*positiveGaussianMoment 3 (3*b/8) t)

private theorem normalAllEnvelope_nonneg {b h t : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h) :
    0 ≤ normalAllEnvelope b h t := by
  unfold normalAllEnvelope normalGauss
  exact add_nonneg (exp_nonneg _) (mul_nonneg hh
    (add_nonneg (add_nonneg (positiveGaussianMoment_nonneg _ _ _)
      (mul_nonneg (by norm_num) (positiveGaussianMoment_nonneg _ _ _)))
      (mul_nonneg (by positivity) (positiveGaussianMoment_nonneg _ _ _))))

theorem normalAllEnvelope_sum {b h shift : ℝ} {n : ℕ} (hb : 0 < b) (hh : 0 ≤ h) :
    sqrt b * (h * (∑ k ∈ Finset.range (n+1), normalAllEnvelope b h (shift+(k:ℝ)*h))) /
       sqrt (2*π) ≤ 1 + b*h^2/5 + (52/45)*h/sqrt b + (13/15)*h^2 := by
  have hbase := gaussian_midpoint_grid_normalized (n:=n+1) (a:=shift-h/2) hb hh
  have hk (k : ℕ) : shift-h/2+(k:ℝ)*h+h/2 = shift+(k:ℝ)*h := by ring
  simp_rw [hk] at hbase
  have hcorr := normalCorrection_lattice (n:=n) (a:=shift) hb hh
  have hπ : 0 < sqrt (2*π) := by positivity
  have hright : 0 ≤ (26/9:ℝ)/sqrt b+(13/6)*h := by positivity
  have hm := mul_le_mul_of_nonneg_left hcorr (show 0 ≤ h/sqrt (2*π) by positivity)
  have hn := mul_le_mul_of_nonneg_left normalizing_constant_le
    (show 0 ≤ h*((26/9:ℝ)/sqrt b+(13/6)*h) by positivity)
  unfold normalAllEnvelope
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hexact : h*((26/9:ℝ)/sqrt b+(13/6)*h)*(2/5) =
      (52/45)*h/sqrt b + (13/15)*h^2 := by ring
  ring_nf at hbase hm hn hexact ⊢
  linarith only [hbase,hm,hn,hexact]

private theorem normalWeight_inside_window {p b : ℝ} {k l : ℕ} (hp : 0 < p) (hp' : p ≤ 1/2)
    (hk : 0 < k) (hl : 0 < l) (hb : 0 ≤ b)
    (hu : |(k:ℝ)/((k:ℝ)+l)-p| ≤ p*(1-p)/3) :
    let N : ℝ := (k:ℝ)+l
    let s := sqrt (N*(p*(1-p)))
    let t := ((k:ℝ)-N*p)/s
    normalWeight p b k l ≤ normalAllEnvelope b (1/s) t := by
  let N : ℝ := (k:ℝ)+l
  let u : ℝ := (k:ℝ)/N
  let v := p*(1-p)
  let s := sqrt (N*v)
  let t := ((k:ℝ)-N*p)/s
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have hN : 0 < N := by dsimp [N]; positivity
  have hv : 0 < v := mul_pos hp (by linarith)
  have hs : 0 < s := sqrt_pos.2 (mul_pos hN hv)
  have hsig : s^2 = N*v := sq_sqrt (by positivity)
  have hcoord : u-p = (v/s)*t := by
    dsimp only [u,t]
    field_simp [hN.ne',hs.ne']
    rw [hsig]
    ring
  have hT : |u-p| ≤ v/3 := hu
  change normalWeight p b k l ≤ normalAllEnvelope b (1/s) t
  rcases le_total t 0 with ht | ht
  · let r := (-t)/s
    have hr : 0 ≤ r := div_nonneg (neg_nonneg.mpr ht) hs.le
    have he : u = p-v*r := by dsimp [r]; linarith [show v*(-t/s) = -((v/s)*t) by ring]
    have hU : u-p ≤ 0 := by rw [hcoord]; exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hv.le hs.le) ht
    have hr' : r ≤ 1/3 := by
      rw [abs_of_nonpos hU] at hT
      apply (le_of_mul_le_mul_left _ hv)
      linarith [show v*r = -(u-p) by linarith]
    have hsr : s*r = -t := by dsimp [r]; field_simp
    have hh := normalWeight_left hp hp' hk hl hb hr hr' he
    change normalWeight p b k l ≤ exp (-(b*(s*r)^2/2)) + r*exp (-(b*(s*r)^2/2)) at hh
    rw [hsr,neg_sq] at hh
    unfold normalAllEnvelope normalGauss positiveGaussianMoment gaussianMoment
    rw [max_eq_left ht, max_eq_right (neg_nonneg.mpr ht)]
    simp only [pow_one,zero_mul,mul_zero,zero_pow (by norm_num : (3:ℕ) ≠ 0), add_zero]
    have hmatch : r*exp (-(b*t^2/2)) = (1/s)*((-t)*exp (-(b/2)*(-t)^2)) := by
      rw [neg_sq, show -(b/2)*t^2 = -(b*t^2/2) by ring]
      dsimp [r]
      ring
    rwa [← hmatch]
  · let r := t/s
    have hr : 0 ≤ r := div_nonneg ht hs.le
    have he : u = p+v*r := by dsimp [r]; linarith [show v*(t/s) = (v/s)*t by ring]
    have hU : 0 ≤ u-p := by rw [hcoord]; exact mul_nonneg (div_nonneg hv.le hs.le) ht
    have hr' : r ≤ 1/3 := by
      rw [abs_of_nonneg hU] at hT
      apply le_of_mul_le_mul_left _ hv
      linarith [show v*r = u-p by linarith]
    have hsr : s*r = t := by dsimp [r]; field_simp
    have hh := normalWeight_right hp hp' hk hl hb hr hr' he
    change normalWeight p b k l ≤
      exp (-(b*(s*r)^2/2)) + (r/12+(b*(s*r)^2/2)*r)*exp (-(3*(b*(s*r)^2/2)/4)) at hh
    rw [hsr] at hh
    unfold normalAllEnvelope normalGauss positiveGaussianMoment gaussianMoment
    rw [max_eq_left (neg_nonpos.mpr ht),max_eq_right ht]
    simp only [pow_one,zero_mul,zero_add]
    rw [show -(3*b/8)*t^2 = -(3*(b*t^2/2)/4) by ring]
    convert hh using 1
    dsimp [r]
    ring



end AgrawalIV1

namespace AgrawalIV1

open Real BinomialAngularKL BigOperators

noncomputable def normalBinomialTerm (n : ℕ) (p b : ℝ) (k : ℕ) : ℝ :=
  countMass n p k * exp ((1-b)*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p))

/-- The complete high-variance branch of Agrawal's IV.1, prior to reflection. -/
theorem normal_binomial_mgf_half {n : ℕ} {p b : ℝ} (hn : 0 < n)
    (hp : 0 < p) (hp' : p ≤ 1/2) (hb : 1/6 ≤ b) (hb' : b ≤ 7/8)
    (hσ : 20 ≤ sqrt ((n:ℝ)*(p*(1-p)))) :
    (∑ k ∈ Finset.range (n+1), normalBinomialTerm n p b k) ≤ 2/sqrt b-1 := by
  let N : ℝ := n
  let v := p*(1-p)
  let s := sqrt (N*v)
  let h := 1/s
  let shift := -N*p/s
  let C := sqrt (2*π)*s
  let I : ℕ → Prop := fun k => |(k:ℝ)/N-p| < v/3
  classical
  let S := Finset.range (n+1)
  let A := S.filter I
  let B := S.filter (fun k => ¬ I k)
  let f := normalBinomialTerm n p b
  let G := fun k : ℕ => normalAllEnvelope b h (shift+(k:ℝ)*h)
  have hN : 0 < N := by dsimp only [N]; exact_mod_cast hn
  have hp1 : p < 1 := by linarith
  have hv : 0 < v := mul_pos hp (sub_pos.mpr hp1)
  have hs : 0 < s := sqrt_pos.2 (mul_pos hN hv)
  have hss : s^2=N*v := sq_sqrt (by positivity)
  have hb0 : 0 < b := by linarith
  have hbs := sqrt_pos.2 hb0
  have hb1 : b ≤ 1 := by linarith
  have hhh : 0 < h := by dsimp [h]; positivity
  have hπ : 0 < sqrt (2*π) := by positivity
  have hC : 0 < C := mul_pos hπ hs
  have hff (k : ℕ) : 0 ≤ f k := mul_nonneg
    (countMass_nonneg n k hp.le hp1.le) (exp_nonneg _)
  have hfG (k : ℕ) (hk : k ∈ A) : C*f k ≤ G k := by
    have hkS : k ∈ S := (Finset.mem_filter.1 hk).1
    have hki : |(k:ℝ)/N-p| < v/3 := (Finset.mem_filter.1 hk).2
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hkS)
    have hk0 : 0 < k := by
      by_contra! hneg
      have hzero : k=0 := by omega
      rw [hzero,Nat.cast_zero,zero_div,zero_sub,abs_neg,abs_of_pos hp] at hki
      dsimp [v] at hki
      nlinarith [sq_nonneg p]
    have hkl : 0 < n-k := by
      by_contra! hneg
      have hequal : k=n := by omega
      have H : (k:ℝ)/N=1 := by rw [hequal]; exact div_self hN.ne'
      rw [H,abs_of_nonneg (show 0 ≤ 1-p by linarith)] at hki
      dsimp [v] at hki
      nlinarith [sq_nonneg (1-p)]
    have hc : (k:ℝ)+(↑(n-k):ℝ)=N := by dsimp [N]; rw [Nat.cast_sub hkn]; ring
    have H := normalWeight_inside_window hp hp' hk0 hkl hb0.le (by rw [hc]; exact hki.le)
    dsimp only at H
    unfold normalWeight at H
    dsimp only at H
    rw [hc] at H
    change C*f k ≤ normalAllEnvelope b (1/s) (shift+(k:ℝ)*h)
    unfold f normalBinomialTerm countMass C
    rw [show shift+(k:ℝ)*h=((k:ℝ)-N*p)/s by dsimp [shift,h]; ring]
    simpa only [N,s,v,mul_assoc] using H
  have hsumG : C*(∑ k ∈ A, f k) ≤ ∑ k ∈ S, G k := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun k hk => hfG k hk).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => normalAllEnvelope_nonneg hb0.le hhh.le))
  have hnormal : sqrt b*(∑ k ∈ A, f k) ≤
      1+b*h^2/5+(52/45)*h/sqrt b+(13/15)*h^2 := by
    have hL := mul_le_mul_of_nonneg_left hsumG
      (show 0 ≤ sqrt b*h/sqrt (2*π) by positivity)
    have hc : (sqrt b*h/sqrt (2*π))*C = sqrt b := by
      dsimp [C,h]
      field_simp [hπ.ne',hs.ne']
    rw [← mul_assoc,hc] at hL
    exact hL.trans (by
      have H := normalAllEnvelope_sum (shift:=shift) (n:=n) hb0 hhh.le
      change sqrt b*(h*(∑ k ∈ S,G k))/sqrt (2*π) ≤ _ at H
      convert H using 1
      ring)
  have hB : ∑ k ∈ B, f k ≤ (2/b)*exp (-b*(s^2/24)) := by
    have hsubset : B ⊆ S.filter (fun k => s^2/24 ≤ N*bernKL ((k:ℝ)/N) p) := by
      intro k hk
      have hkS := (Finset.mem_filter.1 hk).1
      have hnot : ¬ |(k:ℝ)/N-p| < v/3 := (Finset.mem_filter.1 hk).2
      have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hkS)
      have hreal : (k:ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hkn
      have h0 : 0 ≤ (k:ℝ)/N := by positivity
      have h1 : (k:ℝ)/N ≤ 1 := (div_le_one hN).2 hreal
      have hkl := normalKL_outside_window hp hp' h0 h1 (le_of_not_gt hnot)
      refine Finset.mem_filter.2 ⟨hkS,?_⟩
      rw [hss,show N*v/24=N*(v/24) by ring]
      exact mul_le_mul_of_nonneg_left hkl hN.le
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun k _ _ => hff k)).trans
      (binomial_tilt_tail_le (L:=s^2/24) hn hp hp1 hb0 hb1)
  have htail : sqrt b*(∑ k ∈ B, f k) ≤ 2*exp (-(b*s^2/24))/sqrt b := by
    have H := mul_le_mul_of_nonneg_left hB hbs.le
    refine H.trans_eq ?_
    have hbS := sq_sqrt hb0.le
    generalize sqrt b = z at H hbS hbs ⊢
    rw [show -b*(s^2/24)=-(b*s^2/24) by ring]
    have hcz : z*(2/b)=2/z := by rw [← hbS]; field_simp [hbs.ne']
    rw [← mul_assoc,hcz]
    ring
  have hsplit : (∑ k ∈ A, f k)+(∑ k ∈ B, f k) = ∑ k ∈ S, f k :=
    Finset.sum_filter_add_sum_filter_not S I f
  have hnorm : sqrt b*(∑ k ∈ S, f k) ≤ 1+normalError s b 0 2 := by
    have H := add_le_add hnormal htail
    rw [← mul_add,hsplit] at H
    refine H.trans_eq ?_
    unfold normalError
    dsimp [h]
    field_simp [hbs.ne',hs.ne']
    ring
  have hfinal := hnorm.trans (add_le_add_right (normal_budget_two_sided hσ hb hb') 1)
  apply (le_of_mul_le_mul_left _ hbs)
  have htarget : sqrt b*(2/sqrt b-1) = 2-sqrt b := by field_simp [hbs.ne']
  rw [htarget]
  linarith only [hfinal]

theorem normal_binomial_mgf {n : ℕ} {p b : ℝ} (hn : 0 < n)
    (hp : 0 < p) (hp1 : p < 1) (hb : 1/6 ≤ b) (hb' : b ≤ 7/8)
    (hσ : 20 ≤ sqrt ((n:ℝ)*(p*(1-p)))) :
    (∑ k ∈ Finset.range (n+1), normalBinomialTerm n p b k) ≤ 2/sqrt b-1 := by
  by_cases h : p ≤ 1/2
  · exact normal_binomial_mgf_half hn hp h hb hb' hσ
  have hq : 0 < 1-p := sub_pos.mpr hp1
  have hq2 : 1-p ≤ 1/2 := by linarith
  have hσq : 20 ≤ sqrt ((n:ℝ)*((1-p)*(1-(1-p)))) := by
    convert hσ using 3
    ring
  have H := normal_binomial_mgf_half hn hq hq2 hb hb' hσq
  refine le_trans ?_ H
  rw [← Finset.sum_range_reflect (normalBinomialTerm n (1-p) b)]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
  rw [Nat.add_sub_cancel]
  unfold normalBinomialTerm
  rw [reflect_frequency hn hkn, bernKL_reflect, countMass_reflect hkn]

/-- Agrawal Conjecture IV.1 in the high-variance middle-rate regime,
written directly with its original tilt parameter. -/
theorem agrawal_IV1_normal {n : ℕ} {p x : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hx : 1/8 ≤ x) (hx' : x ≤ 5/6)
    (hσ : 20 ≤ sqrt ((n:ℝ)*(p*(1-p)))) :
    (∑ k ∈ Finset.range (n+1), countMass n p k *
      exp (x*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p))) ≤ 2/sqrt (1-x)-1 := by
  have hn : 0 < n := by
    by_contra! h
    have hz : n=0 := by omega
    rw [hz] at hσ
    norm_num at hσ
  have hp0 : 0 < p := by
    by_contra! h
    have hz : p=0 := le_antisymm h hp
    rw [hz] at hσ
    norm_num at hσ
  have hp1 : p < 1 := by
    by_contra! h
    have hz : p=1 := le_antisymm hp' h
    rw [hz] at hσ
    norm_num at hσ
  simpa only [normalBinomialTerm, sub_sub_cancel] using
    normal_binomial_mgf (b:=1-x) hn hp0 hp1 (by linarith) (by linarith) hσ




end AgrawalIV1


open Real Set BigOperators

namespace AgrawalIV1

noncomputable def poissonPoint (j : ℕ) (q : ℝ) : ℝ :=
  exp (-q) * q^j / (j.factorial:ℝ)

noncomputable def poissonPrefix (m : ℕ) (q : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, poissonPoint j q

theorem poissonPoint_pos {q : ℝ} (hq : 0 < q) (j : ℕ) : 0 < poissonPoint j q := by
  unfold poissonPoint
  positivity

private theorem poissonPoint_succ_mul (j : ℕ) (q : ℝ) :
    ((j:ℝ)+1)*poissonPoint (j+1) q = q*poissonPoint j q := by
  unfold poissonPoint
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  have h1 : 0 < (j:ℝ)+1 := by positivity
  have h2 : 0 < (j.factorial:ℝ) := by positivity
  field_simp [h1.ne',h2.ne']
  <;> ring

private theorem poissonPoint_zero_deriv (q : ℝ) :
    HasDerivAt (poissonPoint 0) (-poissonPoint 0 q) q := by
  have he : poissonPoint 0 = (fun x => exp (-x)) := by funext x; simp [poissonPoint]
  rw [he]
  simpa [id_eq] using (hasDerivAt_id q).neg.exp

private theorem poissonPoint_succ_deriv (j : ℕ) (q : ℝ) :
    HasDerivAt (poissonPoint (j+1)) (poissonPoint j q-poissonPoint (j+1) q) q := by
  convert (((hasDerivAt_id q).neg.exp).mul ((hasDerivAt_id q).pow (j+1))).div_const
    ((j+1).factorial:ℝ) using 1
  · rfl
  · simp only [poissonPoint,id_eq, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ, pow_succ]
    have h1 : 0 < (j:ℝ)+1 := by positivity
    have h2 : 0 < (j.factorial:ℝ) := by positivity
    field_simp [h1.ne',h2.ne']
    <;> simp [Pi.neg_apply, Pi.mul_apply, Pi.pow_apply, id_eq] <;> ring

private theorem poissonPrefix_succ_deriv (j : ℕ) (q : ℝ) :
    HasDerivAt (poissonPrefix (j+1)) (-poissonPoint j q) q := by
  induction j with
  | zero =>
    have he : poissonPrefix (0+1) = poissonPoint 0 := by funext x; simp [poissonPrefix]
    rw [he]
    exact poissonPoint_zero_deriv q
  | succ j ih =>
    have hEq : poissonPrefix (j+1+1) =
        fun x => poissonPrefix (j+1) x + poissonPoint (j+1) x := by
      funext x
      exact Finset.sum_range_succ _ _
    rw [hEq]
    convert ih.add (poissonPoint_succ_deriv j q) using 1
    ring

/-- Closed form for the normalized cubic on the interval [m,m+1]. -/
noncomputable def poissonCubicWindow (m : ℕ) (q : ℝ) : ℝ :=
  let d := q-(m:ℝ)
  (2-(2*d-d^2)/q)*poissonPoint m q - poissonPrefix m q/q

theorem poissonCubicWindow_deriv (j : ℕ) {q : ℝ} (hq : 0 < q) :
    let m := j+1
    let d := q-(m:ℝ)
    HasDerivAt (poissonCubicWindow m)
      ((poissonPrefix m q - ((m:ℝ)-d^2*(1-d))*poissonPoint m q)/q^2) q := by
  let m := j+1
  let d := q-(m:ℝ)
  have hP : poissonPoint j q = (m:ℝ)*poissonPoint m q/q := by
    apply (eq_div_iff hq.ne').2
    have H := poissonPoint_succ_mul j q
    simpa [m,mul_comm] using H.symm
  have hC : HasDerivAt (fun x : ℝ => 2-(2*(x-(m:ℝ))-(x-(m:ℝ))^2)/x)
      (-(((2-2*d)*q)-(2*d-d^2))/q^2) q := by
    have hd := (hasDerivAt_id q).sub_const (m:ℝ)
    convert ((((hd.const_mul 2).sub (hd.pow 2)).div (hasDerivAt_id q) hq.ne').const_sub 2)
      using 1
    · rfl
    · simp [d,id_eq]
      ring
  change HasDerivAt (poissonCubicWindow m)
    ((poissonPrefix m q - ((m:ℝ)-d^2*(1-d))*poissonPoint m q)/q^2) q
  have hg := (hC.mul (poissonPoint_succ_deriv j q)).sub
    ((poissonPrefix_succ_deriv j q).div (hasDerivAt_id q) hq.ne')
  convert hg using 1
  · rfl
  · simp only [id_eq]
    rw [hP]
    dsimp only [d,m]
    field_simp [hq.ne']
    <;> ring

private theorem poissonPoint_mono_up_to {m : ℕ} {q : ℝ} (hq : 0 < q) (hm : (m:ℝ) ≤ q)
    {i : ℕ} (hi : i ≤ m) : poissonPoint i q ≤ poissonPoint m q := by
  have h (j : ℕ) (hij : i ≤ j) : j ≤ m → poissonPoint i q ≤ poissonPoint j q := by
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j hij ih =>
      intro hj
      have hjq : (j:ℝ)+1 ≤ q := by
        have h := (show ((j+1:ℕ):ℝ) ≤ (m:ℝ) by exact_mod_cast hj).trans hm
        simpa using h
      apply (ih (Nat.le_of_succ_le hj)).trans
      apply (le_of_mul_le_mul_left _ hq)
      rw [← poissonPoint_succ_mul]
      exact mul_le_mul_of_nonneg_right hjq (poissonPoint_pos hq _).le
  exact h m hi le_rfl

private theorem poissonPrefix_deficit {m : ℕ} {q : ℝ} (hm : 2 ≤ m) (hq : (m:ℝ) ≤ q) :
    poissonPrefix m q ≤ ((m:ℝ)-1/2)*poissonPoint m q := by
  have h2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hqp : 0 < q := by linarith
  have hp0 : poissonPoint 0 q ≤ poissonPoint m q/2 := by
    have hh := poissonPoint_succ_mul 0 q
    norm_num at hh
    have hm0 := poissonPoint_mono_up_to hqp hq (show 1 ≤ m by omega)
    have hh' := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ q by linarith)
      (poissonPoint_pos hqp 0).le
    linarith
  have hv : poissonPrefix m q ≤
      ∑ i ∈ Finset.range m, (if i=0 then poissonPoint m q/2 else poissonPoint m q) := by
    apply Finset.sum_le_sum
    intro i hi
    split_ifs with h
    · rw [h]; exact hp0
    · exact poissonPoint_mono_up_to hqp hq (le_of_lt (Finset.mem_range.mp hi))
  have hsum : (∑ i ∈ Finset.range m, (if i=0 then poissonPoint m q/2 else poissonPoint m q)) =
      ((m:ℝ)-1/2)*poissonPoint m q := by
    have hsplit (i : ℕ) : (if i=0 then poissonPoint m q/2 else poissonPoint m q) =
        poissonPoint m q - if i=0 then poissonPoint m q/2 else 0 := by
      by_cases h : i=0 <;> simp [h] <;> ring
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
      Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (show 0 < m by omega))]
    ring
  exact hv.trans_eq hsum

/-- The cubic closed form decreases on every unit Poisson mean interval
starting at a positive integer; no finite mesh or numerical oracle is used. -/
theorem poissonCubicWindow_antitone {m : ℕ} (hm : 0 < m) :
    AntitoneOn (poissonCubicWindow m) (Icc (m:ℝ) ((m:ℝ)+1)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hj : (0:ℝ) < (j+1:ℕ) := by positivity
  have hd (q : ℝ) (hq : (j+1:ℕ) ≤ q) := poissonCubicWindow_deriv j (hj.trans_le hq)
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · intro q hq
    exact (hd q hq.1).continuousAt.continuousWithinAt
  · intro q hq
    exact (hd q (interior_subset hq).1).differentiableAt.differentiableWithinAt
  · intro q hq
    have hmem : q ∈ Icc (((j+1:ℕ):ℝ)) (((j+1:ℕ):ℝ)+1) := interior_subset hq
    rw [(hd q hmem.1).deriv]
    let d : ℝ := q-((j+1:ℕ):ℝ)
    have hd0 : 0 ≤ d := sub_nonneg.mpr hmem.1
    have hd1 : d ≤ 1 := by dsimp [d]; linarith [hmem.2]
    have he0 : 0 ≤ d*(1-d) := mul_nonneg hd0 (by linarith)
    have he1 : d*(1-d) ≤ 1/4 := by nlinarith [sq_nonneg (d-1/2)]
    have hE : d^2*(1-d) ≤ 1/4 := by
      nlinarith only [mul_le_mul hd1 he1 he0 zero_le_one]
    have hqp := hj.trans_le hmem.1
    have hineq : poissonPrefix (j+1) q ≤
        (((j+1:ℕ):ℝ)-d^2*(1-d))*poissonPoint (j+1) q := by
      by_cases hz : j=0
      · subst j
        have ht : poissonPrefix 1 q = poissonPoint 1 q/q := by
          apply (eq_div_iff hqp.ne').2
          simpa [poissonPrefix,mul_comm] using (poissonPoint_succ_mul 0 q).symm
        have hqeq : q=1+d := by dsimp [d]; norm_num
        have hx : d^2*(1-d)*q ≤ d := by
          rw [hqeq]
          nlinarith only [sq_nonneg (d^2), mul_nonneg (show 0 ≤ 1-d by linarith) hd0]
        rw [ht]
        norm_num only [Nat.zero_add,Nat.cast_one]
        change poissonPoint 1 q/q ≤ (1-d^2*(1-d))*poissonPoint 1 q
        apply (div_le_iff₀ hqp).2
        have hY : (1:ℝ) ≤ (1-d^2*(1-d))*q := by nlinarith only [hx,hqeq]
        calc
          poissonPoint 1 q ≤ ((1-d^2*(1-d))*q)*poissonPoint 1 q := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hY (poissonPoint_pos hqp 1).le
          _ = _ := by ring
      · exact (poissonPrefix_deficit (show 2 ≤ j+1 by omega) hmem.1).trans
          (mul_le_mul_of_nonneg_right (by linarith) (poissonPoint_pos hqp _).le)
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hineq) (sq_nonneg _)

private theorem poissonCubicWindow_next (m : ℕ) :
    poissonCubicWindow (m+1) ((m:ℝ)+1) = poissonCubicWindow m ((m:ℝ)+1) := by
  have hp : poissonPoint (m+1) ((m:ℝ)+1) = poissonPoint m ((m:ℝ)+1) := by
    exact mul_left_cancel₀ (by positivity : (m:ℝ)+1 ≠ 0) (poissonPoint_succ_mul m _)
  have H : poissonPrefix (m+1) ((m:ℝ)+1) =
      poissonPrefix m ((m:ℝ)+1) + poissonPoint m ((m:ℝ)+1) :=
    Finset.sum_range_succ _ _
  unfold poissonCubicWindow
  rw [hp,H,Nat.cast_add,Nat.cast_one]
  ring

private theorem poissonCubicWindow_integer_le (j : ℕ) :
    poissonCubicWindow (j+1) ((j:ℝ)+1) ≤ exp (-1) := by
  induction j with
  | zero =>
    norm_num [poissonCubicWindow,poissonPrefix,poissonPoint]
    linarith
  | succ j ih =>
    rw [Nat.cast_succ]
    have h1 := poissonCubicWindow_next (j+1)
    rw [Nat.cast_succ] at h1
    rw [h1]
    have hmon := poissonCubicWindow_antitone (m:=j+1) (by omega)
    have H : poissonCubicWindow (j+1) (((j+1:ℕ):ℝ)+1) ≤
        poissonCubicWindow (j+1) ((j+1:ℕ):ℝ) :=
      hmon ⟨le_rfl,by linarith⟩ ⟨by linarith,le_rfl⟩ (by linarith)
    push_cast at H
    exact H.trans ih

/-- The lower cubic cap follows from the unique maximum at Poisson mean one. -/
theorem poissonCubicWindow_le_exp_neg_one {m : ℕ} {q : ℝ} (hq : 0 < q)
    (hm : (m:ℝ) ≤ q) (hm' : q ≤ (m:ℝ)+1) :
    poissonCubicWindow m q ≤ exp (-1) := by
  cases m with
  | zero =>
    have hq1 : q ≤ 1 := by simpa using hm'
    have hEq : poissonCubicWindow 0 q = q*exp (-q) := by
      simp [poissonCubicWindow,poissonPrefix,poissonPoint]
      field_simp
      <;> ring
    rw [hEq]
    have haux := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (q-1)) (exp_nonneg (-q))
    rw [← exp_add,show q-1 + -q = -1 by ring] at haux
    linarith
  | succ j =>
    have H : poissonCubicWindow (j+1) q ≤ poissonCubicWindow (j+1) ((j+1:ℕ):ℝ) :=
      poissonCubicWindow_antitone (m:=j+1) (by omega)
        ⟨le_rfl,by linarith⟩ ⟨hm,hm'⟩ hm
    exact H.trans (by simpa using poissonCubicWindow_integer_le j)

theorem exp_neg_one_le_cubic_cap : exp (-1:ℝ) ≤ 37/100 := by
  have hex := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at hex
  rw [exp_neg, ← one_div]
  apply (div_le_iff₀ (exp_pos _)).2
  linarith






end AgrawalIV1

namespace AgrawalIV1

open Real Set BigOperators

private theorem poisson_finite_shift (q : ℝ) (H : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ Finset.range (m+1), ((i:ℝ)*poissonPoint i q*H i)) =
      q*(∑ i ∈ Finset.range m, (poissonPoint i q*H (i+1))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m.succ+1=(m+1)+1 by omega, Finset.sum_range_succ,ih]
    rw [Finset.sum_range_succ,Nat.cast_add,Nat.cast_one,
      poissonPoint_succ_mul]
    ring

private theorem poisson_finite_center (q : ℝ) (m : ℕ) :
    (∑ i ∈ Finset.range (m+1), (poissonPoint i q*(q-(i:ℝ)))) = q*poissonPoint m q := by
  calc
    _ = q*(∑ i ∈ Finset.range (m+1), poissonPoint i q) -
        ∑ i ∈ Finset.range (m+1), ((i:ℝ)*poissonPoint i q*(1:ℝ)) := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [poisson_finite_shift q (fun _ => 1) m,Finset.sum_range_succ]
      simp only [mul_one]
      ring

/-- Exact finite summation-by-parts identity for the normalized lower cubic.
For q in [m,m+1] these are all the positive summands of the Poisson moment. -/
theorem poissonCubicWindow_eq_finite {q : ℝ} (hq : 0 < q) (m : ℕ) :
    (∑ j ∈ Finset.range (m+1), (poissonPoint j q*(q-(j:ℝ))^3))/q^2 =
      poissonCubicWindow m q := by
  let d := q-(m:ℝ)
  let H : ℕ → ℝ := fun i => (q-(i:ℝ))^2
  have hcube : (∑ i ∈ Finset.range (m+1), (poissonPoint i q*(q-(i:ℝ))^3)) =
      q*((∑ i ∈ Finset.range (m+1), (poissonPoint i q*H i)) -
        ∑ i ∈ Finset.range m, (poissonPoint i q*H (i+1))) := by
    calc
      _ = q*(∑ i ∈ Finset.range (m+1), (poissonPoint i q*H i)) -
          ∑ i ∈ Finset.range (m+1), ((i:ℝ)*poissonPoint i q*H i) := by
        rw [Finset.mul_sum,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [H]
        ring
      _ = _ := by rw [poisson_finite_shift]; ring
  have hdif : ((∑ i ∈ Finset.range (m+1), (poissonPoint i q*H i)) -
        ∑ i ∈ Finset.range m, (poissonPoint i q*H (i+1))) =
      (∑ i ∈ Finset.range m, (poissonPoint i q*(2*(q-(i:ℝ))-1))) + poissonPoint m q*d^2 := by
    rw [Finset.sum_range_succ,add_sub_right_comm,← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [H]
    push_cast
    ring
  have hcenter := poisson_finite_center q m
  rw [Finset.sum_range_succ] at hcenter
  have ht : (∑ i ∈ Finset.range m, (poissonPoint i q*(2*(q-(i:ℝ))-1))) =
      2*(q*poissonPoint m q - poissonPoint m q*d) - poissonPrefix m q := by
    have hE : (∑ i ∈ Finset.range m, (poissonPoint i q*(2*(q-(i:ℝ))-1))) =
        2*(∑ i ∈ Finset.range m, (poissonPoint i q*(q-(i:ℝ)))) - poissonPrefix m q := by
      unfold poissonPrefix
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hE]
    dsimp [d]
    linarith only [hcenter]
  rw [hcube,hdif,ht]
  unfold poissonCubicWindow
  dsimp [d]
  field_simp [hq.ne']
  <;> ring

theorem poisson_lower_cubic_finite_cap {q : ℝ} (hq : 0 < q) {m : ℕ}
    (hm : (m:ℝ) ≤ q) (hm' : q ≤ (m:ℝ)+1) :
    (∑ j ∈ Finset.range (m+1), (poissonPoint j q*(q-(j:ℝ))^3))/q^2 ≤ 37/100 := by
  rw [poissonCubicWindow_eq_finite hq]
  exact (poissonCubicWindow_le_exp_neg_one hq hm hm').trans exp_neg_one_le_cubic_cap

/-- Sharp analytic bound on the actual Poisson cubic, with all means
and all natural counts included. The sum has finite support. -/
theorem poisson_lower_cubic_sharp {q : ℝ} (hq : 0 < q) :
    (∑' j : ℕ, poissonPoint j q*(max 0 (q-(j:ℝ)))^3)/q^2 ≤ exp (-1) := by
  let m := ⌊q⌋₊
  have hm : (m:ℝ) ≤ q := Nat.floor_le hq.le
  have hm' : q < (m:ℝ)+1 := Nat.lt_floor_add_one q
  rw [tsum_eq_sum (s:=Finset.range (m+1))]
  · have he : (∑ j ∈ Finset.range (m+1), (poissonPoint j q*(max 0 (q-(j:ℝ)))^3)) =
        ∑ j ∈ Finset.range (m+1), (poissonPoint j q*(q-(j:ℝ))^3) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
      have hjq : (j:ℝ) ≤ q := (show (j:ℝ) ≤ (m:ℝ) by exact_mod_cast hjm).trans hm
      rw [max_eq_right (sub_nonneg.mpr hjq)]
    rw [he,poissonCubicWindow_eq_finite hq]
    exact poissonCubicWindow_le_exp_neg_one hq hm hm'.le
  · intro j hj
    have hjm : m+1 ≤ j := by simpa only [Finset.mem_range,not_lt] using hj
    have hjq : q ≤ (j:ℝ) := hm'.le.trans (by exact_mod_cast hjm)
    simp [max_eq_left (sub_nonpos.mpr hjq)]





end AgrawalIV1


open Real BigOperators

namespace AgrawalIV1

theorem real_exp_hasSum (t : ℝ) :
    HasSum (fun j : ℕ => t^j/(j.factorial:ℝ)) (exp t) := by
  rw [Real.exp_eq_exp_ℝ]
  simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using
    (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) t)

private theorem exp_tail₂ (t : ℝ) :
    (∑' j : ℕ, t^(j+2)/((j+2).factorial:ℝ)) = exp t-1-t := by
  have h := (real_exp_hasSum t).summable.sum_add_tsum_nat_add 2
  have he : (∑ j ∈ Finset.range 2, t^j/(j.factorial:ℝ)) = 1+t := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [(real_exp_hasSum t).tsum_eq,he] at h
  linarith

/-- A positive second-order exponential remainder scales at most quadratically. -/
theorem exp_remainder_scale {r t : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (ht : 0 ≤ t) :
    exp (r*t)-1-r*t ≤ r^2*(exp t-1-t) := by
  let f : ℕ → ℝ := fun j => (r*t)^(j+2)/((j+2).factorial:ℝ)
  let g : ℕ → ℝ := fun j => t^(j+2)/((j+2).factorial:ℝ)
  have hf : Summable f := (summable_nat_add_iff 2).2 (real_exp_hasSum (r*t)).summable
  have hg : Summable g := (summable_nat_add_iff 2).2 (real_exp_hasSum t).summable
  have hpoint (j : ℕ) : f j ≤ r^2*g j := by
    have hp : r^(j+2) ≤ r^2 := pow_le_pow_of_le_one hr hr' (by omega)
    unfold f g
    rw [mul_pow]
    calc
      _ ≤ (r^2*t^(j+2))/((j+2).factorial:ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp (by positivity)) (by positivity)
      _ = _ := by ring
  have H := Summable.tsum_le_tsum hpoint hf (hg.mul_left (r^2))
  rw [tsum_mul_left] at H
  simpa only [f,g,exp_tail₂] using H

private theorem small_tilt_target {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/8) :
