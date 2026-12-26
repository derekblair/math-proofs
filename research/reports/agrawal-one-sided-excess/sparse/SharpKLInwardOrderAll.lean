import SharpKLInwardTinyCentralMiddle
import SharpKLInwardWedgeHighAll

namespace SharpKL
open Real Set
open scoped BigOperators
set_option maxRecDepth 15000

theorem inward_tiny_central {n : ℕ} (hn : 1024≤n) {p a : ℝ}
    (hp : 0<p) (hp' : p≤(2:ℝ)^(-96:ℤ)) (ha : 0<a)
    (hσ : a*(n:ℝ)∈Icc (9/25) 64) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a)≤2/exp 1 := by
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
  have hC : (591/1000:ℝ)<2/exp 1 := by
    apply (lt_div_iff₀ (exp_pos _)).2
    linarith only [exp_one_lt_d9]
  rw [(signedMoment_hasDerivAt n p (1-a)).deriv,original_to_fitted hn₀ hp hp₁]
  have h := mul_le_mul_of_nonneg_left hDecomp (show 0≤2*sqrt a by positivity)
  simp only [mul_add] at h
  change 2*sqrt a*(∑ k ∈ Finset.range (m+1), F k)≤1/1000 at hLo
  change 2*sqrt a*(∑ k ∈ Finset.range (n+1), F k)≤_
  linarith only [h,hLo,hMid,hFar,hC]

/-- Entire inward half for every tilt once n≥1024, with no
restrictions on either expected count or scaled tilt. -/
theorem inward_order_sharp {n : ℕ} (hn : 1024≤n) {p a : ℝ}
    (hp : 0<p) (hp' : p≤1/2) (ha : a∈Icc (0:ℝ) 1) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a)≤2/exp 1 := by
  have hp₁ : p<1 := by linarith only [hp']
  have hn₀ : 0<n := by omega
  have hnR : (1024:ℝ)≤n := by exact_mod_cast hn
  by_cases h : a*(n:ℝ)≤9/25
  · exact signed_large_n_small_sample_tilt hn hp hp₁ ha.1 h
  by_cases hT : 64≤a*(n:ℝ)
  · exact inward_order_high_all hn hp hp' ha hT
  by_cases hP : p≤1/4
  · by_cases hsmall : (2:ℝ)^(-96:ℤ)≤p
    · exact inward_order_compact_lowP hn₀ ha.1 hnR ⟨hsmall,hP⟩
        ⟨by linarith only [le_of_not_ge h],le_of_not_ge hT⟩
    have hA : 0<a := by
      rcases ha.1.eq_or_lt with hh|hh
      · rw [←hh,zero_mul] at h
        norm_num at h
      · exact hh
    exact inward_tiny_central hn hp (le_of_not_ge hsmall) hA
      ⟨le_of_not_ge h,le_of_not_ge hT⟩
  · exact inward_order_near_half hn ⟨le_of_not_ge hP,hp'⟩ ha

#print axioms inward_tiny_central
#print axioms inward_order_sharp
end SharpKL
