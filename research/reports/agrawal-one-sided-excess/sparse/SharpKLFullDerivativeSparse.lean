import SharpKLFullDerivative
import SharpKLBothSignsLargeOrder

namespace SharpKL
open Real Set
open scoped BigOperators

theorem inward_tiny_central_591 {n : ℕ} (hn : 1024≤n) {p a : ℝ}
    (hp : 0<p) (hp' : p≤(2:ℝ)^(-96:ℤ)) (ha : 0<a)
    (hσ : a*(n:ℝ)∈Icc (9/25) 64) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a)≤591/1000 := by
  have hn₀ : 0<n := by omega
  have hnR : (0:ℝ)<n := by exact_mod_cast hn₀
  have hp₁ : p<1 := hp'.trans_lt (by norm_num)
  let m := n/2^48
  let F := fun k => fittedMass n k*gatedKernel n k p a
  have hM : m≤n := Nat.div_le_self _ _
  have hNC (k : ℕ) (h : k≤n) : 0≤F k := by
    dsimp [F]
    apply mul_nonneg (by unfold fittedMass; positivity)
    unfold gatedKernel kernel
    split
    · rename_i hS
      exact mul_nonneg (mul_nonneg ha.le (binScore_nonneg_signed hn₀ h hp hp₁ hS.le)) (exp_pos _).le
    · exact le_rfl
  have hLm : (∑ k ∈ Finset.range (n+1), if k≤m then F k else 0) =
      ∑ k ∈ Finset.range (m+1), F k := by
    rw [←Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  have hDecomp : (∑ k ∈ Finset.range (n+1), F k)≤
      (∑ k ∈ Finset.range (m+1), F k)+inwardTinyMiddle n p a+inwardFarMass n p a (1/2) := by
    rw [←hLm]
    unfold inwardTinyMiddle inwardFarMass
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k hk
    have hkN : k≤n := by have h := Finset.mem_range.mp hk; omega
    have hf := hNC k hkN
    have hB (R : Prop) [Decidable R] : 0≤(if R then F k else 0) := by split <;> positivity
    change F k≤(if k≤m then F k else 0)+(if m<k ∧ 2*k≤n then F k else 0)+
      (if (1/2:ℝ)≤(k:ℝ)/(n:ℝ) then F k else 0)
    by_cases h : k≤m
    · rw [if_pos h]
      linarith only [hB (m<k ∧ 2*k≤n), hB ((1/2:ℝ)≤(k:ℝ)/(n:ℝ))]
    by_cases hK : 2*k≤n
    · rw [if_neg h,if_pos (show m<k ∧ 2*k≤n from ⟨lt_of_not_ge h,hK⟩),zero_add]
      exact le_add_of_nonneg_right (hB ((1/2:ℝ)≤(k:ℝ)/(n:ℝ)))
    have hR : (1/2:ℝ)≤(k:ℝ)/(n:ℝ) := by
      apply (le_div_iff₀ hnR).2
      have hc : (n:ℝ)≤2*(k:ℝ) := by exact_mod_cast (le_of_not_ge hK)
      linarith only [hc]
    rw [if_neg h, if_neg (show ¬(m<k ∧ 2*k≤n) from fun hh => hK hh.2),if_pos hR]
    simp
  have hG : sqrt p≤1/2 := (sqrt_tiny_probability hp hp').trans (by norm_num)
  have hRate : (23/2:ℝ)≤unitUpperKL p (1/2) := by
    have h := inward_tinyP_gate_linear hp hp' (show (1/2:ℝ)∈Icc (sqrt p) 1 from ⟨hG,by norm_num⟩)
    linarith only [h]
  have hLo := inward_tiny_central_low hn₀ hp ha.le hσ.2
  have hMid := inward_tiny_central_middle hn₀ hp hp' ha
  have hFar := inward_tiny_central_far_counts hn hp hp₁ ha.le
    (show (1/2:ℝ)∈Icc 0 1 from ⟨by norm_num,by norm_num⟩) hσ.1 hRate
  rw [(signedMoment_hasDerivAt n p (1-a)).deriv,original_to_fitted hn₀ hp hp₁]
  have h := mul_le_mul_of_nonneg_left hDecomp (show 0≤2*sqrt a by positivity)
  simp only [mul_add] at h
  change 2*sqrt a*(∑ k ∈ Finset.range (m+1), F k)≤1/1000 at hLo
  change 2*sqrt a*(∑ k ∈ Finset.range (n+1), F k)≤_
  linarith only [h,hLo,hMid,hFar]

/-- The normalized full derivative is precisely the sum of two signed
normalized derivatives, including at the fitted mean. -/
theorem fullDerivative_two_signed {n : ℕ} (hn : 0<n) (p a : ℝ) :
    2*a*sqrt a*deriv (fullKLMoment n p) (1-a) =
      2*a*sqrt a*deriv (signedMoment n p) (1-a) +
      2*a*sqrt a*deriv (signedMoment n (1-p)) (1-a) := by
  have hfun : fullKLMoment n p =
      fun s => signedMoment n p s+signedMoment n (1-p) s-1 := by
    funext s
    rw [fullKLMoment_two_signs hn,lowerSignedMoment_reflect]
  let s := (1:ℝ)-a
  have h₁ := signedMoment_hasDerivAt n p s
  have h₂ := signedMoment_hasDerivAt n (1-p) s
  have h₃ : HasDerivAt (fullKLMoment n p)
      (originalSlope n p s+originalSlope n (1-p) s) (1-a) := by
    rw [hfun]
    exact (h₁.add h₂).sub_const 1
  have hD₁ : deriv (signedMoment n p) (1-a)=originalSlope n p s := h₁.deriv
  have hD₂ : deriv (signedMoment n (1-p)) (1-a)=originalSlope n (1-p) s := h₂.deriv
  rw [h₃.deriv,hD₁,hD₂]
  ring

/-- On the entire extreme-probability central-tilt regime, the sharper
two-sided constant follows by sharing the slack of the inward branch. -/
theorem fullDerivative_tiny_central {n : ℕ} (hn : 1024≤n) {p a : ℝ}
    (hp : 0<p) (hp' : p≤(2:ℝ)^(-96:ℤ)) (ha : a∈Icc (0:ℝ) 1)
    (hσ : a*(n:ℝ)∈Icc (9/25) 64) :
    2*a*sqrt a*deriv (fullKLMoment n p) (1-a)≤2*log 2 := by
  have hN : 0<n := by omega
  have hP : p≤1/2 := hp'.trans (by norm_num)
  have hA : 0<a := by
    rcases ha.1.eq_or_lt with h|h
    · have hBad := hσ.1
      rw [←h,zero_mul] at hBad
      norm_num at hBad
    · exact h
  have hin := inward_tiny_central_591 hn hp hp' hA hσ
  have hout := outward_sharp_all hN ⟨hp.le,hP⟩ ha
  have hc : (2:ℝ)/exp 1≤736/1000 := by
    apply (div_le_iff₀ (exp_pos _)).2
    linarith only [exp_one_gt_d9]
  rw [fullDerivative_two_signed hN]
  linarith only [hin,hout.trans hc,log_two_gt_d9]

#print axioms fullDerivative_two_signed
#print axioms fullDerivative_tiny_central
end SharpKL
