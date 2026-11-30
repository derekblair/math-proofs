
namespace AgrawalIV1
open Real

theorem analytic_mode_eq (k : ℕ) : AgrawalPoissonTail.mode k = poissonMode k := by
  unfold AgrawalPoissonTail.mode poissonMode
  have H : (exp 1)^k = exp (k:ℝ) := by
    rw [←Real.exp_nat_mul,mul_one]
  rw [div_pow,H,Real.exp_neg]
  simp only [div_eq_mul_inv]
  ring

theorem analytic_upper_term_eq (q a : ℝ) (k : ℕ) :
    AgrawalPoissonCore.upperTerm a q k = poissonSignedRight q a k := by
  unfold AgrawalPoissonCore.upperTerm poissonSignedRight poissonSignedWeight
    AgrawalPoissonCore.integrand AgrawalPoissonShape.excess AgrawalPoissonDensity.poissonDev poissonDev
  rw [analytic_mode_eq]

theorem analytic_lower_term_eq (q a : ℝ) (k : ℕ) :
    AgrawalPoissonCore.lowerTerm a q k = poissonSignedLeft q a k := by
  unfold AgrawalPoissonCore.lowerTerm poissonSignedLeft poissonSignedWeight
    AgrawalPoissonCore.integrand AgrawalPoissonShape.excess AgrawalPoissonDensity.poissonDev poissonDev
  rw [analytic_mode_eq]

def analyticRateCase (t : ℕ × ℕ × ℕ) : ℚ×ℚ×ℚ :=
  ((t.1:ℚ)/t.2.1, ((Nat.sqrt (t.1*10^12/t.2.1)):ℚ)/10^6, (t.2.2:ℚ)/signedScale)

set_option maxRecDepth 50000 in
theorem analyticRateCase_mem : ∀ t ∈ adReplayRates,
    analyticRateCase t ∈ AgrawalPoissonCaps.analyticCases := by
  simp only [adReplayRates,List.mem_cons,List.not_mem_nil,or_false]
  rintro t (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  all_goals decide +kernel

theorem poissonRight_analytic_existing {t : ℕ×ℕ×ℕ} (ht : t ∈ adReplayRates) {q : ℝ}
    (hq : 1 ≤ q) (K : ℕ) :
    (∑ k ∈ Finset.Ico 0 (K+1),poissonSignedRight q ((t.1:ℝ)/t.2.1) k) ≤
      (t.2.2:ℝ)/signedScale := by
  have h := AgrawalPoissonCore.certified_upper (analyticRateCase_mem t ht) hq K
  simp only [analyticRateCase,Rat.cast_div,Rat.cast_natCast,analytic_upper_term_eq] at h
  rwa [Nat.Ico_zero_eq_range]

theorem poissonLeft_analytic_existing {t : ℕ×ℕ×ℕ} (ht : t ∈ adReplayRates) {q : ℝ}
    (hq : 900 ≤ q) (K : ℕ) :
    (∑ k ∈ Finset.Ico 0 (K+1),poissonSignedLeft q ((t.1:ℝ)/t.2.1) k) ≤
      (t.2.2:ℝ)/signedScale := by
  have h := AgrawalPoissonCore.certified_lower (analyticRateCase_mem t ht) hq K
  simp only [analyticRateCase,Rat.cast_div,Rat.cast_natCast,analytic_lower_term_eq] at h
  rwa [Nat.Ico_zero_eq_range]

#print axioms analyticRateCase_mem
#print axioms poissonRight_analytic_existing
#print axioms poissonLeft_analytic_existing
end AgrawalIV1

namespace AgrawalIV1
open Real

theorem leftClipCount_ge {y : ℕ} (hy : 0 < y) :
    (y:ℝ)/1024 ≤ (((y-1)/1024+1:ℕ):ℝ) := by
  have h : y ≤ 1024*((y-1)/1024+1) := by omega
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<1024)).2
  have H : (y:ℝ) ≤ 1024*(((y-1)/1024+1:ℕ):ℝ) := by exact_mod_cast h
  simpa only [mul_comm] using H

theorem poissonLeft_truncate {y K : ℕ} {q a : ℝ}
    (hy : 0 < y) (hq : q ≤ (y:ℝ)/1024) (hK : (y-1)/1024 ≤ K) :
    (∑ k ∈ Finset.Ico 0 (K+1),poissonSignedLeft q a k) =
      ∑ k ∈ Finset.Ico 0 ((y-1)/1024+1),poissonSignedLeft q a k := by
  symm
  apply Finset.sum_subset
  · intro k hk
    have H := (Finset.mem_Ico.1 hk).2
    exact Finset.mem_Ico.2 ⟨Nat.zero_le _,by omega⟩
  · intro k hk hk'
    have H : (y-1)/1024+1 ≤ k := by
      by_contra hi
      exact hk' (Finset.mem_Ico.2 ⟨Nat.zero_le _,Nat.lt_of_not_ge hi⟩)
    have H' : (((y-1)/1024+1:ℕ):ℝ) ≤ (k:ℝ) := by exact_mod_cast H
    simp [poissonSignedLeft,not_lt.mpr (hq.trans ((leftClipCount_ge hy).trans H'))]
#print axioms leftClipCount_ge
#print axioms poissonLeft_truncate
end AgrawalIV1
