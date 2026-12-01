import SharpKLOutwardBase
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace SharpKL
open Real Set
open scoped BigOperators

theorem actualMass_sum_one (n : ℕ) (p : ℝ) :
    (∑ k ∈ Finset.range (n+1), actualMass n k p)=1 := by
  have h := add_pow p (1-p) n
  rw [show p+(1-p)=1 by ring,one_pow] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro k _
  unfold actualMass
  ring

theorem signedMoment_at_zero (n : ℕ) (p : ℝ) : signedMoment n p 0=1 := by
  unfold signedMoment
  simp only [zero_mul,exp_zero,ite_self,mul_one]
  exact actualMass_sum_one n p

theorem lowerSignedMoment_at_zero (n : ℕ) (p : ℝ) : lowerSignedMoment n p 0=1 := by
  rw [lowerSignedMoment_reflect,signedMoment_at_zero]

noncomputable def sharpExcessMajorant (C s : ℝ) : ℝ :=
  1+C*((sqrt (1-s))⁻¹-1)

theorem sharpExcessMajorant_hasDerivAt (C : ℝ) {s : ℝ} (hs : s<1) :
    HasDerivAt (sharpExcessMajorant C) (C/(2*(1-s)*sqrt (1-s))) s := by
  have hp := sub_pos.mpr hs
  have h := (hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id s)
  have hS := h.sqrt hp.ne'
  have hv := hS.inv (sqrt_pos.mpr hp).ne'
  have hM := ((hv.sub_const 1).const_mul C).const_add 1
  convert hM using 1
  · rfl
  · change C/(2*(1-s)*sqrt (1-s))=
      C*(-((0-1)/(2*sqrt (1-s)))/(sqrt (1-s))^2)
    rw [sq_sqrt hp.le]
    field_simp [hp.ne',(sqrt_pos.mpr hp).ne'] <;> ring

/-- A pointwise normalized derivative cap implies the corresponding
sharp one-sided moment excess, by monotonicity of the majorant difference. -/
theorem moment_excess_of_normalized_derivative {f : ℝ → ℝ} {C t : ℝ}
    (h0 : f 0=1) (ht : 0≤t) (ht₁ : t<1)
    (hDiff : ∀ s∈Icc (0:ℝ) t, DifferentiableAt ℝ f s)
    (hCap : ∀ a∈Icc (0:ℝ) 1, 2*a*sqrt a*deriv f (1-a)≤C) :
    f t≤sharpExcessMajorant C t := by
  let g := fun s => sharpExcessMajorant C s-f s
  have hG (s : ℝ) (hs : s∈Icc (0:ℝ) t) :
      HasDerivAt g (C/(2*(1-s)*sqrt (1-s))-deriv f s) s :=
    (sharpExcessMajorant_hasDerivAt C (hs.2.trans_lt ht₁)).sub (hDiff s hs).hasDerivAt
  have hMono : MonotoneOn g (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun s hs => (hG s hs).continuousAt.continuousWithinAt)
    · intro s hs
      exact (hG s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hS : s∈Icc (0:ℝ) t := interior_subset hs
      rw [(hG s hS).deriv]
      apply sub_nonneg.mpr
      have hs₁ := hS.2.trans_lt ht₁
      have hp := sub_pos.mpr hs₁
      apply (le_div_iff₀ (by positivity)).2
      have h := hCap (1-s) ⟨hp.le,by linarith only [hS.1]⟩
      rw [show 1-(1-s)=s by ring] at h
      simpa only [mul_comm (deriv f s)] using h
  have hh := hMono (show (0:ℝ)∈Icc 0 t from ⟨le_rfl,ht⟩)
    (show t∈Icc 0 t from ⟨ht,le_rfl⟩) ht
  have hG0 : g 0=0 := by simp [g,h0,sharpExcessMajorant]
  rw [hG0] at hh
  exact sub_nonneg.mp hh

theorem signedMoment_excess_of_cap (n : ℕ) (p : ℝ) {C t : ℝ}
    (ht : 0≤t) (ht₁ : t<1)
    (hCap : ∀ a∈Icc (0:ℝ) 1,
      2*a*sqrt a*deriv (signedMoment n p) (1-a)≤C) :
    signedMoment n p t≤sharpExcessMajorant C t :=
  moment_excess_of_normalized_derivative (signedMoment_at_zero n p) ht ht₁
    (fun s _ => (signedMoment_hasDerivAt n p s).differentiableAt) hCap

noncomputable def fullKLMoment (n : ℕ) (p s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), actualMass n k p*exp (s*binScore n k p)

theorem fullKLMoment_two_signs {n : ℕ} (hn : 0<n) (p s : ℝ) :
    fullKLMoment n p s=signedMoment n p s+lowerSignedMoment n p s-1 := by
  rw [←actualMass_sum_one n p]
  unfold fullKLMoment signedMoment lowerSignedMoment
  rw [←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hk₀ : k≤n := by have h := Finset.mem_range.mp hk; omega
  rcases lt_trichotomy ((n:ℝ)*p) (k:ℝ) with h|h|h
  · rw [if_pos h,if_neg (not_lt.mpr h.le)]
    ring
  · rw [if_neg (not_lt.mpr h.ge),if_neg (not_lt.mpr h.le)]
    have hnR : (0:ℝ)<n := by exact_mod_cast hn
    have he : p=(k:ℝ)/(n:ℝ) := (eq_div_iff hnR.ne').2 (by linarith only [h])
    have hz : binScore n k p=0 := he.symm ▸ binScore_at_fitted hn hk₀
    simp [hz]
  · rw [if_neg (not_lt.mpr h.le),if_pos h]
    ring

theorem fullKLMoment_excess_of_two_caps {n : ℕ} (hn : 0<n) (p : ℝ) {C t : ℝ}
    (ht : 0≤t) (ht₁ : t<1)
    (hUpper : ∀ a∈Icc (0:ℝ) 1,2*a*sqrt a*deriv (signedMoment n p) (1-a)≤C)
    (hLower : ∀ a∈Icc (0:ℝ) 1,2*a*sqrt a*deriv (lowerSignedMoment n p) (1-a)≤C) :
    fullKLMoment n p t≤sharpExcessMajorant (2*C) t := by
  have h₀ := signedMoment_excess_of_cap n p ht ht₁ hUpper
  rw [lowerSignedMoment_reflect] at hLower
  have h₁ := signedMoment_excess_of_cap n (1-p) ht ht₁ hLower
  rw [fullKLMoment_two_signs hn,lowerSignedMoment_reflect]
  unfold sharpExcessMajorant at h₀ h₁ ⊢
  linarith only [h₀,h₁]

#print axioms signedMoment_excess_of_cap
#print axioms fullKLMoment_excess_of_two_caps
end SharpKL
