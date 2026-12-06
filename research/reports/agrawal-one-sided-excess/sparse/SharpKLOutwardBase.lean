import SharpKLEquality
import SharpKLTinyInward
import SharpKLInwardUpTo32

namespace SharpKL
open Real
open scoped BigOperators

theorem fitted_mass_reflect {n k : ℕ} (hk : k≤n) :
    fittedMass n (n-k)=fittedMass n k := by
  unfold fittedMass
  rw [Nat.choose_symm hk,show n-(n-k)=k by omega]
  ring

theorem actual_mass_reflect {n k : ℕ} (hk : k≤n) (p : ℝ) :
    actualMass n (n-k) (1-p)=actualMass n k p := by
  unfold actualMass
  rw [Nat.choose_symm hk,show n-(n-k)=k by omega,show 1-(1-p)=p by ring]
  ring

theorem bin_score_reflect {n k : ℕ} (hk : k≤n) (p : ℝ) :
    binScore n (n-k) (1-p)=binScore n k p := by
  unfold binScore scoreFun
  rw [show n-(n-k)=k by omega,show 1-(1-p)=p by ring]
  ring

/-- The moment restricted to observations k below the mean np. -/
noncomputable def lowerSignedMoment (n : ℕ) (p s : ℝ) : ℝ :=
    ∑ k ∈ Finset.range (n+1), actualMass n k p *
      (if (k:ℝ)<(n:ℝ)*p then exp (s*binScore n k p) else 1)

theorem lowerSignedMoment_reflect (n : ℕ) (p : ℝ) :
    lowerSignedMoment n p = signedMoment n (1-p) := by
  funext s
  unfold lowerSignedMoment signedMoment
  rw [←Finset.sum_range_reflect (fun k => actualMass n k (1-p) *
    (if (n:ℝ)*(1-p)<(k:ℝ) then exp (s*binScore n k (1-p)) else 1)) (n+1)]
  simp only [Nat.add_sub_cancel_right]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k≤n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [actual_mass_reflect hkn,bin_score_reflect hkn]
  have heq : ((n:ℝ)*(1-p)<((n-k:ℕ):ℝ)) ↔ (k:ℝ)<(n:ℝ)*p := by
    rw [Nat.cast_sub hkn]
    constructor <;> intro h <;> linarith only [h]
  by_cases h : (k:ℝ)<(n:ℝ)*p
  · rw [if_pos h, if_pos (heq.mpr h)]
  · rw [if_neg h, if_neg (fun h' => h (heq.mp h'))]

/-- With at most one expected failure only the all-success count is active. -/
theorem endpoint_only_sharp {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p<1) (ha : a≤1) (hq : (n:ℝ)*(1-p)≤1) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a) ≤ 2/exp 1 := by
  rw [(signedMoment_hasDerivAt n p (1-a)).deriv,original_to_fitted hn hp hp']
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hS : (n:ℝ)-1≤(n:ℝ)*p := by linarith only [hq]
  rw [Finset.sum_range_succ]
  have hz : (∑ k ∈ Finset.range n, fittedMass n k*gatedKernel n k p a)=0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hkr : (k:ℝ)+1≤n := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    have hg : (k:ℝ)≤(n:ℝ)*p := by linarith only [hkr,hS]
    simp [gatedKernel,not_lt.mpr hg]
  have hFit : fittedMass n n=1 := by simp [fittedMass,hnR.ne']
  rw [hz,zero_add,hFit,one_mul]
  have hR : sqrt a≤1 := by simpa using sqrt_le_sqrt ha
  have hK : gatedKernel n n p a ≤ exp (-1) := by
    unfold gatedKernel
    split
    · exact kernel_peak _
    · positivity
  calc
    _ ≤ 2*sqrt a*exp (-1) := mul_le_mul_of_nonneg_left hK (by positivity)
    _ ≤ 2*1*exp (-1) := mul_le_mul_of_nonneg_right (by linarith only [hR]) (by positivity)
    _ = 2/exp 1 := by rw [mul_one,exp_neg,div_eq_mul_inv]

theorem outward_lower_at_most_one {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p<1) (ha : a≤1) (hq : (n:ℝ)*p≤1) :
    2*a*sqrt a*deriv (lowerSignedMoment n p) (1-a) ≤ 2/exp 1 := by
  rw [lowerSignedMoment_reflect]
  apply endpoint_only_sharp hn (by linarith only [hp']) (by linarith only [hp]) ha
  simpa using hq

theorem signedMoment_zero_deriv (n : ℕ) (s : ℝ) :
    deriv (signedMoment n 0) s = 0 := by
  have hFun : signedMoment n 0 = fun _ => signedMoment n 0 0 := by
    funext t
    unfold signedMoment
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k=0
    · subst k
      simp
    · have hp : actualMass n k 0=0 := by simp [actualMass,zero_pow hk]
      rw [hp,zero_mul,zero_mul]
  rw [hFun,deriv_const]

theorem signedMoment_one_deriv (n : ℕ) (s : ℝ) :
    deriv (signedMoment n 1) s = 0 := by
  have hFun : signedMoment n 1 = fun _ => signedMoment n 1 0 := by
    funext t
    unfold signedMoment
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : (k:ℝ)≤n := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp [not_lt.mpr hkn]
  rw [hFun,deriv_const]

theorem both_signs_up_to_two {n : ℕ} (hn : 0<n) (h2 : n≤2) {p a : ℝ}
    (hp : 0≤p) (hp' : p≤1) (ha : 0≤a) (ha' : a≤1) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a) ≤ 2/exp 1 ∧
    2*a*sqrt a*deriv (lowerSignedMoment n p) (1-a) ≤ 2/exp 1 := by
  have upper (q : ℝ) (hq0 : 0≤q) (hq1 : q≤1) :
      2*a*sqrt a*deriv (signedMoment n q) (1-a) ≤ 2/exp 1 := by
    rcases hq0.eq_or_lt with he|hq
    · subst q
      rw [signedMoment_zero_deriv,mul_zero]
      positivity
    rcases hq1.eq_or_lt with he|hq1'
    · subst q
      rw [signedMoment_one_deriv,mul_zero]
      positivity
    by_cases hB : q≤1/2
    · exact derivative_inward_up_to_32 hn (by omega) hq hB ha ha'
    have hn2 : (n:ℝ)≤2 := by exact_mod_cast h2
    have hm := mul_le_mul hn2 (show 1-q≤1/2 by linarith only [hB])
      (show 0≤1-q by linarith only [hq1']) (by norm_num : (0:ℝ)≤2)
    exact endpoint_only_sharp hn hq hq1' ha' (by linarith only [hm])
  rw [lowerSignedMoment_reflect]
  exact ⟨upper p hp hp',upper (1-p) (by linarith only [hp']) (by linarith only [hp])⟩

theorem both_signs_tiny {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p<1) (ha : 0≤a) (ha' : a≤1)
    (hq : (n:ℝ)*min p (1-p)≤exp (-34)) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a) ≤ 2/exp 1 ∧
    2*a*sqrt a*deriv (lowerSignedMoment n p) (1-a) ≤ 2/exp 1 := by
  have he : exp (-34:ℝ)≤1 := exp_le_one_iff.mpr (by norm_num)
  have hpR : 0<1-p := sub_pos.mpr hp'
  have hpR' : 1-p<1 := by linarith only [hp]
  rw [lowerSignedMoment_reflect]
  rcases le_total p (1-p) with h|h
  · rw [min_eq_left h] at hq
    refine ⟨derivative_tiny_intensity_inward hn hp hp' ha hq,?_⟩
    apply endpoint_only_sharp hn hpR hpR' ha'
    simpa using hq.trans he
  · rw [min_eq_right h] at hq
    exact ⟨endpoint_only_sharp hn hp hp' ha' (hq.trans he),
      derivative_tiny_intensity_inward hn hpR hpR' ha hq⟩

#print axioms lowerSignedMoment_reflect
#print axioms endpoint_only_sharp
#print axioms outward_lower_at_most_one
#print axioms both_signs_up_to_two
#print axioms both_signs_tiny
end SharpKL
