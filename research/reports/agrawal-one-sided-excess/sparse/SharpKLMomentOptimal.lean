import SharpKLMomentConsequence

namespace SharpKL
open Real Set

/-- No smaller coefficient bounds the upper signed moment, even at one fixed
sample size and the single sharpness probability. -/
theorem signedMoment_excess_constant_optimal {n : ℕ} (hn : 0<n) {C : ℝ}
    (h : ∀ t∈Icc (0:ℝ) (1/2),
      signedMoment n (exp (-(1/(n:ℝ)))) t≤sharpExcessMajorant C t) :
    2/exp 1≤C := by
  let p := exp (-(1/(n:ℝ)))
  let g := fun t => sharpExcessMajorant C t-signedMoment n p t
  have h0 : g 0=0 := by simp [g,signedMoment_at_zero,sharpExcessMajorant]
  have hm : IsMinOn g (Icc (0:ℝ) (1/2)) 0 := by
    intro t ht
    rw [h0]
    exact sub_nonneg.mpr (h t ht)
  have hd₀ : deriv (signedMoment n p) 0=1/exp 1 := by
    have hd := derivative_sharp_attained_for_every_order hn
    change 2*deriv (signedMoment n p) 0=2/exp 1 at hd
    calc
      _ = (2*deriv (signedMoment n p) 0)/2 := by ring
      _ = (2/exp 1)/2 := by rw [hd]
      _ = _ := by ring
  have hd₁ : HasDerivAt (sharpExcessMajorant C) (C/2) 0 := by
    simpa using (sharpExcessMajorant_hasDerivAt C (show (0:ℝ)<1 by norm_num))
  have hd₂ : HasDerivAt (signedMoment n p) (1/exp 1) 0 := by
    rw [←hd₀]
    exact (signedMoment_hasDerivAt n p 0).differentiableAt.hasDerivAt
  have hd : HasDerivAt g (C/2-1/exp 1) 0 := hd₁.sub hd₂
  have hdir : (1/2:ℝ)∈posTangentConeAt (Icc (0:ℝ) (1/2)) 0 := by
    apply mem_posTangentConeAt_of_segment_subset
    rw [zero_add,segment_eq_Icc (by norm_num : (0:ℝ)≤1/2)]
  have hr := hm.isLocalMinOn.hasFDerivWithinAt_nonneg
    hd.hasDerivWithinAt.hasFDerivWithinAt hdir
  change 0≤(1/2:ℝ)*(C/2-1/exp 1) at hr
  have h₁ : 0≤C/2-1/exp 1 :=
    by linarith only [hr]
  calc
    (2:ℝ)/exp 1 = 2*(1/exp 1) := by ring
    _ ≤ C := by linarith only [h₁]

#print axioms signedMoment_excess_constant_optimal
end SharpKL
