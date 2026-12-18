import SharpKLMomentConsequence

namespace SharpKL
open Real Set
open scoped BigOperators

theorem fullMoment_hasDerivAt_from_two_signs {n : ℕ} (hn : 0<n) (p t : ℝ) :
    HasDerivAt (fullKLMoment n p)
      (deriv (signedMoment n p) t + deriv (lowerSignedMoment n p) t) t := by
  have hUpper := (signedMoment_hasDerivAt n p t).differentiableAt.hasDerivAt
  have hLower : DifferentiableAt ℝ (lowerSignedMoment n p) t := by
    rw [lowerSignedMoment_reflect]
    exact (signedMoment_hasDerivAt n (1-p) t).differentiableAt
  have hEq : fullKLMoment n p = fun s => signedMoment n p s + lowerSignedMoment n p s - 1 :=
    funext (fullKLMoment_two_signs hn p)
  rw [hEq]
  exact (hUpper.add hLower.hasDerivAt).sub_const 1

theorem fullMoment_normalized_derivative_add {n : ℕ} (hn : 0<n) (p a : ℝ) :
    2*a*sqrt a*deriv (fullKLMoment n p) (1-a) =
      2*a*sqrt a*deriv (signedMoment n p) (1-a) +
      2*a*sqrt a*deriv (lowerSignedMoment n p) (1-a) := by
  rw [(fullMoment_hasDerivAt_from_two_signs hn p (1-a)).deriv]
  ring

theorem fullMoment_excess_of_joint_cap {n : ℕ} (hn : 0<n) (p : ℝ) {C t : ℝ}
    (ht : 0≤t) (ht' : t<1)
    (hCap : ∀ a∈Icc (0:ℝ) 1,
      2*a*sqrt a*deriv (signedMoment n p) (1-a) +
      2*a*sqrt a*deriv (lowerSignedMoment n p) (1-a)≤C) :
    fullKLMoment n p t≤sharpExcessMajorant C t := by
  have h0 : fullKLMoment n p 0=1 := by
    rw [fullKLMoment_two_signs hn,signedMoment_at_zero,lowerSignedMoment_at_zero]
    norm_num
  refine moment_excess_of_normalized_derivative h0 ht ht'
    (fun s _ => (fullMoment_hasDerivAt_from_two_signs hn p s).differentiableAt) ?_
  intro a ha
  rw [fullMoment_normalized_derivative_add hn]
  exact hCap a ha

theorem fullMoment_one_half (t : ℝ) :
    fullKLMoment 1 (1/2) t = exp (t*log 2) := by
  have hlog : log (1/2:ℝ) = -log 2 := by rw [one_div,Real.log_inv]
  have h0 : binScore 1 0 (1/2) = log 2 := by
    norm_num [binScore,scoreFun,hlog]
  have h1 : binScore 1 1 (1/2) = log 2 := by
    norm_num [binScore,scoreFun,hlog]
  unfold fullKLMoment
  rw [show (1:ℕ)+1=2 by decide,Finset.sum_range_succ,Finset.sum_range_one,h0,h1]
  norm_num [actualMass]; ring

theorem fullMoment_excess_log_two_necessary {C : ℝ}
    (h : ∀ t∈Icc (0:ℝ) (1/2),
      fullKLMoment 1 (1/2) t≤sharpExcessMajorant C t) :
    2*log 2≤C := by
  let g := fun t => sharpExcessMajorant C t-fullKLMoment 1 (1/2) t
  have h0 : g 0=0 := by
    change sharpExcessMajorant C 0-fullKLMoment 1 (1/2) 0=0
    rw [fullMoment_one_half]
    simp [sharpExcessMajorant]
  have hm : IsMinOn g (Icc (0:ℝ) (1/2)) 0 := by
    intro t ht
    rw [h0]
    exact sub_nonneg.mpr (h t ht)
  have hdM : HasDerivAt (sharpExcessMajorant C) (C/2) 0 := by
    simpa using (sharpExcessMajorant_hasDerivAt C (show (0:ℝ)<1 by norm_num))
  have hh : (fullKLMoment 1 (1/2)) = fun t => exp (t*log 2) :=
    funext fullMoment_one_half
  have hdF : HasDerivAt (fullKLMoment 1 (1/2)) (log 2) 0 := by
    rw [hh]
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const (log 2)).exp)
  have hd : HasDerivAt g (C/2-log 2) 0 := hdM.sub hdF
  have hdir : (1/2:ℝ)∈posTangentConeAt (Icc (0:ℝ) (1/2)) 0 := by
    apply mem_posTangentConeAt_of_segment_subset
    rw [zero_add,segment_eq_Icc (by norm_num : (0:ℝ)≤1/2)]
  have hle := hm.isLocalMinOn.hasFDerivWithinAt_nonneg
    hd.hasDerivWithinAt.hasFDerivWithinAt hdir
  change 0≤(1/2:ℝ)*(C/2-log 2) at hle
  linarith

#print axioms fullMoment_normalized_derivative_add
#print axioms fullMoment_excess_of_joint_cap
#print axioms fullMoment_one_half
#print axioms fullMoment_excess_log_two_necessary
end SharpKL
