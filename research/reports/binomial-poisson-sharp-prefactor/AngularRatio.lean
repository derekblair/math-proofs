import Mathlib
namespace BinomialPoisson
open Real Set

private theorem xcos_le_sin {a : ℝ} (ha : a ∈ Icc (0:ℝ) π) :
    a*cos a ≤ sin a := by
  let F := fun x : ℝ => sin x - x*cos x
  have hF (x : ℝ) : HasDerivAt F (x*sin x) x := by
    have h := (hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (hasDerivAt_cos x))
    convert h using 1
    · rfl
    · simp only [id_eq]
      ring
  have hm : MonotoneOn F (Icc (0:ℝ) π) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · fun_prop
    · exact fun x _ => (hF x).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hF x).deriv]
      exact mul_nonneg hx'.1 (sin_nonneg_of_nonneg_of_le_pi hx'.1 hx'.2)
  simpa [F] using hm (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl,pi_pos.le⟩) ha ha.1

theorem sinc_antitone : AntitoneOn (fun x : ℝ => sin x/x) (Ioo 0 π) := by
  let f := fun x : ℝ => sin x/x
  have hd {x : ℝ} (hx : x ∈ Ioo 0 π) :
      HasDerivAt f ((cos x*x-sin x)/x^2) x := by
    have h := (hasDerivAt_sin x).div (hasDerivAt_id x) hx.1.ne'
    have hf : (sin / (id : ℝ → ℝ)) = f := by funext y; rfl
    rw [hf] at h
    simpa using h
  apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
  · exact continuous_sin.continuousOn.div continuous_id.continuousOn (fun _ hx => hx.1.ne')
  · exact fun _ hx => (hd (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' := interior_subset hx
    rw [(hd hx').deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg x)
    linarith [xcos_le_sin (show x ∈ Icc (0:ℝ) π from ⟨hx'.1.le,hx'.2.le⟩),mul_comm x (cos x)]

theorem angular_ratio {t u : ℝ} (ht : 0<t) (h : t≤u) (hu : u<π/2) :
    t/u ≤ sin (2*t)/sin (2*u) := by
  have htu : 0<u := ht.trans_le h
  have hsu : 0<sin (2*u) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hh := sinc_antitone (show 2*t ∈ Ioo (0:ℝ) π from ⟨by linarith,by linarith⟩)
    (show 2*u ∈ Ioo (0:ℝ) π from ⟨by linarith,by linarith⟩) (by linarith)
  have hmul := (div_le_div_iff₀ (show 0<2*u by linarith) (show 0<2*t by linarith)).1 hh
  exact (div_le_div_iff₀ htu hsu).2 (by nlinarith)
#print axioms sinc_antitone
#print axioms angular_ratio
end BinomialPoisson
