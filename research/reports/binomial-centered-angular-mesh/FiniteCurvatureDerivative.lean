
namespace AgrawalIV1
open Real Filter Set
open scoped Topology

theorem countKL_fit_log {N k q : ℝ} (hq : 0<q) (hN : q<N) :
    countKL N k q = k*log k+(N-k)*log (N-k)-k*log q-(N-k)*log (N-q) := by
  have h (z t : ℝ) (ht : t≠0) : z*log (z/t)=z*log z-z*log t := by
    by_cases hz : z=0
    · simp [hz]
    · rw [log_div hz ht]
      ring
  unfold countKL poissonDev
  rw [h _ _ hq.ne',h _ _ (sub_pos.mpr hN).ne']
  ring

theorem countKL_hasDerivAt_fit {N k q : ℝ} (hq : 0<q) (hN : q<N) :
    HasDerivAt (countKL N k) (-k/q+(N-k)/(N-q)) q := by
  have h₀ := Real.hasDerivAt_log hq.ne'
  have h₁ := ((hasDerivAt_id q).const_sub N).log (sub_pos.mpr hN).ne'
  have hD := (((h₀.const_mul k).const_sub (k*log k+(N-k)*log (N-k))).sub
      (h₁.const_mul (N-k)))
  have hv : -(k*q⁻¹) - (N-k)*(-1/(N-q)) = -k/q+(N-k)/(N-q) := by
    field_simp [hq.ne',(sub_pos.mpr hN).ne']
    ring
  simp only [id_eq] at hD
  rw [hv] at hD
  apply hD.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hq hN] with x hx
  exact countKL_fit_log hx.1 hx.2

theorem countKL_fit_deriv2 {N k q : ℝ} (hq : 0<q) (hN : q<N) :
    HasDerivAt (fun x : ℝ => -k/x+(N-k)/(N-x)) (k/q^2+(N-k)/(N-q)^2) q := by
  have hd₀ := (hasDerivAt_const q (-k)).div (hasDerivAt_id q) hq.ne'
  have hd₁ := (hasDerivAt_const q (N-k)).div ((hasDerivAt_id q).const_sub N) (sub_pos.mpr hN).ne'
  convert hd₀.add hd₁ using 1
  · funext x; rfl
  · simp

#print axioms countKL_hasDerivAt_fit
#print axioms countKL_fit_deriv2
end AgrawalIV1
