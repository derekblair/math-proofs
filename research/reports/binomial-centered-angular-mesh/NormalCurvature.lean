import Mathlib

open Real Set

namespace AgrawalIV1

noncomputable def normalKL (u p : ℝ) : ℝ :=
  u * log (u / p) + (1 - u) * log ((1 - u) / (1 - p))

noncomputable def normalSlope (u p : ℝ) : ℝ :=
  log (u / p) - log ((1 - u) / (1 - p))

theorem normalKL_hasDerivAt {u p : ℝ} (hu : 0 < u) (hu1 : u < 1)
    (hp : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun v => normalKL v p) (normalSlope u p) u := by
  have h := hasDerivAt_id u
  have hq : HasDerivAt (fun v : ℝ => 1 - v) (-1) u := by
    simpa using h.const_sub (1 : ℝ)
  have hl := (h.div_const p).log (div_ne_zero hu.ne' hp.ne')
  have hr := (hq.div_const (1-p)).log (div_ne_zero (sub_pos.mpr hu1).ne' (sub_pos.mpr hp1).ne')
  convert (h.mul hl).add (hq.mul hr) using 1
  · rfl
  · simp only [normalSlope, id_eq]
    field_simp [hu.ne', hp.ne', (sub_ne_zero.mpr hu1.ne'), (sub_ne_zero.mpr hp1.ne')]
    <;> ring

theorem normalSlope_hasDerivAt {u p : ℝ} (hu : 0 < u) (hu1 : u < 1)
    (hp : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun v => normalSlope v p) (1 / (u * (1-u))) u := by
  have h := hasDerivAt_id u
  have hq : HasDerivAt (fun v : ℝ => 1 - v) (-1) u := by
    simpa using h.const_sub (1 : ℝ)
  have hl := (h.div_const p).log (div_ne_zero hu.ne' hp.ne')
  have hr := (hq.div_const (1-p)).log (div_ne_zero (sub_pos.mpr hu1).ne' (sub_pos.mpr hp1).ne')
  convert hl.sub hr using 1
  · rfl
  · simp only [id_eq]
    field_simp [hu.ne', hp.ne', (sub_ne_zero.mpr hu1.ne'), (sub_ne_zero.mpr hp1.ne')]
    <;> ring

private theorem quadratic_of_curvature {f g d : ℝ → ℝ} {l h p u C : ℝ}
    (hp : p ∈ Icc l h) (hu : u ∈ Icc l h)
    (hf : ∀ x ∈ Icc l h, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Icc l h, HasDerivAt g (d x) x)
    (hd : ∀ x ∈ Icc l h, C ≤ d x) (hfp : f p = 0) (hgp : g p = 0) :
    C / 2 * (u-p)^2 ≤ f u := by
  let F : ℝ → ℝ := fun x => f x - C/2*(x-p)^2
  let G : ℝ → ℝ := fun x => g x - C*(x-p)
  have hF (x) (hx : x ∈ Icc l h) : HasDerivAt F (G x) x := by
    convert (hf x hx).sub (((hasDerivAt_id x).sub_const p).pow 2 |>.const_mul (C/2)) using 1
    · rfl
    · simp [G, id_eq]
      <;> ring
  have hG (x) (hx : x ∈ Icc l h) : HasDerivAt G (d x - C) x := by
    convert (hg x hx).sub (((hasDerivAt_id x).sub_const p).const_mul C) using 1
    · rfl
    · simp
  have hM : MonotoneOn G (Icc l h) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc l h)
    · exact fun x hx => (hG x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hG x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hG x (interior_subset hx)).deriv]
      exact sub_nonneg.mpr (hd x (interior_subset hx))
  have hpF : F p = 0 := by simp [F, hfp]
  have hpG : G p = 0 := by simp [G, hgp]
  have hres : 0 ≤ F u := by
    rcases le_total p u with hpu | hup
    · have hsub : Icc p u ⊆ Icc l h :=
        fun _ hx => ⟨hp.1.trans hx.1, hx.2.trans hu.2⟩
      have hm : MonotoneOn F (Icc p u) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc p u)
        · exact fun x hx => (hF x (hsub hx)).continuousAt.continuousWithinAt
        · exact fun x hx => (hF x (hsub (interior_subset hx))).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' := interior_subset hx
          rw [(hF x (hsub hx')).deriv, ← hpG]
          exact hM hp (hsub hx') hx'.1
      simpa only [hpF] using hm ⟨le_rfl,hpu⟩ ⟨hpu,le_rfl⟩ hpu
    · have hsub : Icc u p ⊆ Icc l h :=
        fun _ hx => ⟨hu.1.trans hx.1, hx.2.trans hp.2⟩
      have hm : AntitoneOn F (Icc u p) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc u p)
        · exact fun x hx => (hF x (hsub hx)).continuousAt.continuousWithinAt
        · exact fun x hx => (hF x (hsub (interior_subset hx))).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' := interior_subset hx
          rw [(hF x (hsub hx')).deriv, ← hpG]
          exact hM (hsub hx') hp hx'.2
      simpa only [hpF] using hm ⟨le_rfl,hup⟩ ⟨hup,le_rfl⟩ hup
  exact sub_nonneg.mp hres

theorem normalKL_of_var_upper {l h u p B : ℝ} (hl : 0 < l) (hh : h < 1)
    (hp : p ∈ Icc l h) (hu : u ∈ Icc l h)
    (hB : ∀ v ∈ Icc l h, v*(1-v) ≤ B) :
    (u-p)^2 / (2*B) ≤ normalKL u p := by
  have hp0 := hl.trans_le hp.1
  have hp1 := hp.2.trans_lt hh
  have hb := mul_pos hp0 (sub_pos.mpr hp1) |>.trans_le (hB p hp)
  have h := quadratic_of_curvature (f := fun v => normalKL v p)
      (g := fun v => normalSlope v p) (d := fun v => 1 / (v*(1-v))) (C := 1/B)
      hp hu (fun _ hv => normalKL_hasDerivAt (hl.trans_le hv.1) (hv.2.trans_lt hh) hp0 hp1)
      (fun _ hv => normalSlope_hasDerivAt (hl.trans_le hv.1) (hv.2.trans_lt hh) hp0 hp1)
      (fun v hv => div_le_div_of_nonneg_left zero_le_one
        (mul_pos (hl.trans_le hv.1) (sub_pos.mpr (hv.2.trans_lt hh))) (hB v hv))
      (by simp [normalKL, hp0.ne', (sub_ne_zero.mpr hp1.ne')])
      (by simp [normalSlope, hp0.ne', (sub_ne_zero.mpr hp1.ne')])
  convert h using 1
  field_simp

theorem normalKL_window_left {p r : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2)
    (hr : 0 ≤ r) (hr' : r ≤ 1/3) :
    (p * (1-p)*r)^2 / (2*p*(1-p)) ≤ normalKL (p-p*(1-p)*r) p := by
  have hv : 0 < p*(1-p) := mul_pos hp (by linarith)
  have he : p-p*(1-p)*r ≤ p := sub_le_self _ (mul_nonneg hv.le hr)
  have he0 : 0 < p-p*(1-p)*r := by
    have h : (1-p)*r ≤ 1/3 := by
      calc
        (1-p)*r ≤ 1*r := mul_le_mul_of_nonneg_right (by linarith) hr
        _ ≤ 1/3 := by simpa using hr'
    have hh := mul_le_mul_of_nonneg_left h hp.le
    nlinarith
  have h := normalKL_of_var_upper (l := p-p*(1-p)*r) (h := p) (B := p*(1-p))
    he0 (by linarith) ⟨he, le_rfl⟩ ⟨le_rfl, he⟩ (by
      intro v hv'
      have hx : 0 ≤ (p-v)*(1-p-v) := mul_nonneg (sub_nonneg.mpr hv'.2) (by linarith [hv'.2])
      nlinarith)
  convert h using 1
  ring

theorem normalKL_window_right {p r : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2)
    (hr : 0 ≤ r) (hr' : r ≤ 1/3) :
    (p*(1-p)*r)^2 / (2*(p*(1-p)*(1+r))) ≤ normalKL (p+p*(1-p)*r) p := by
  have hv : 0 < p*(1-p) := mul_pos hp (by linarith)
  have he : p ≤ p+p*(1-p)*r := le_add_of_nonneg_right (mul_nonneg hv.le hr)
  have he1 : p+p*(1-p)*r < 1 := by
    have h : p*r ≤ 1/6 := by
      calc
        p*r ≤ (1/2)*r := mul_le_mul_of_nonneg_right hp' hr
        _ ≤ 1/6 := by linarith
    have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ 1-p by linarith)
    nlinarith
  have h := normalKL_of_var_upper (l := p) (h := p+p*(1-p)*r)
    (B := p*(1-p)*(1+r)) hp he1 ⟨le_rfl,he⟩ ⟨he,le_rfl⟩ (by
      intro v hv'
      have hx : 0 ≤ (v-p)*(2*p) := mul_nonneg (sub_nonneg.mpr hv'.1) (by positivity)
      nlinarith [sq_nonneg (v-p),hv'.2])
  convert h using 1
  ring

/-- Lower variance enclosure for the left half of the Stirling prefactor. -/
theorem normalVar_window_left {p r : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2)
    (hr : 0 ≤ r) (hr' : r ≤ 1/3) :
    p*(1-p)*(1-r) ≤ (p-p*(1-p)*r)*(1-(p-p*(1-p)*r)) := by
  have hv : 0 ≤ p*(1-p) := mul_nonneg hp.le (by linarith)
  have hpr : (1-p)*r ≤ 1 := by
    calc
      (1-p)*r ≤ 1*r := mul_le_mul_of_nonneg_right (by linarith) hr
      _ ≤ 1 := by linarith
  have hh : 0 ≤ 2*p - p*(1-p)*r := by
    nlinarith [mul_le_mul_of_nonneg_left hpr hp.le]
  calc
    p*(1-p)*(1-r) ≤ p*(1-p)*(1-r) + (p*(1-p)*r)*(2*p-p*(1-p)*r) :=
      le_add_of_nonneg_right (mul_nonneg (mul_nonneg hv hr) hh)
    _ = _ := by ring

/-- Lower variance enclosure for the right half of the Stirling prefactor. -/
theorem normalVar_window_right {p r : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2)
    (hr : 0 ≤ r) :
    p*(1-p)*(1-r^2/4) ≤ (p+p*(1-p)*r)*(1-(p+p*(1-p)*r)) := by
  have hv : 0 ≤ p*(1-p) := mul_nonneg hp.le (by linarith)
  have hquarter : 0 ≤ 1/4-p*(1-p) := by nlinarith [sq_nonneg (p-1/2)]
  calc
    p*(1-p)*(1-r^2/4) ≤ p*(1-p)*(1-r^2/4) +
        (p*(1-p))*((1-2*p)*r + (1/4-p*(1-p))*r^2) :=
      le_add_of_nonneg_right (mul_nonneg hv
        (add_nonneg (mul_nonneg (by linarith) hr) (mul_nonneg hquarter (sq_nonneg _))))
    _ = _ := by ring

#print axioms normalVar_window_left
#print axioms normalVar_window_right
#print axioms normalKL_of_var_upper
#print axioms normalKL_window_left
#print axioms normalKL_window_right
end AgrawalIV1
