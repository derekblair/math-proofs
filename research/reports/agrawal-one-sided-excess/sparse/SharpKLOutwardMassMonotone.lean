import SharpKLOutwardHighIntensity

namespace SharpKL
open Real Set

private noncomputable def fittedGrowthLog (t : ℝ) : ℝ := t*log (1+t⁻¹)

private theorem fittedGrowthLog_deriv {t : ℝ} (ht : 0<t) :
    HasDerivAt fittedGrowthLog (log (1+t⁻¹)-(t+1)⁻¹) t := by
  have ht' : t≠0 := ht.ne'
  have hT : 0<1+t⁻¹ := by positivity
  have h := (hasDerivAt_const t (1:ℝ)).add ((hasDerivAt_id t).inv ht')
  have hg := (Real.hasDerivAt_log hT.ne').comp t h
  convert (hasDerivAt_id t).mul hg using 1
  · rfl
  · simp only [Function.comp_apply,Pi.add_apply,Pi.inv_apply,id_eq,zero_add]
    have hU : 1+t≠0 := by positivity
    field_simp [ht',hU,show t+1≠0 by positivity]
    ring

private theorem fittedGrowthLog_mono : MonotoneOn fittedGrowthLog (Ioi (0:ℝ)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    (fun x hx => (fittedGrowthLog_deriv hx).continuousAt.continuousWithinAt)
  · intro x hx
    exact (fittedGrowthLog_deriv (mem_Ioi.mp (interior_subset hx))).differentiableAt.differentiableWithinAt
  · intro x hx
    have hX := mem_Ioi.mp (interior_subset hx)
    rw [(fittedGrowthLog_deriv hX).deriv]
    have hP : 0<1+x⁻¹ := by positivity
    have hh := log_le_sub_one_of_pos (inv_pos.mpr hP)
    rw [log_inv] at hh
    have hEq : (1+x⁻¹)⁻¹-1=-(x+1)⁻¹ := by
      field_simp [hX.ne',show 0<(x+1) by positivity |>.ne']
      <;> ring
    rw [hEq] at hh
    linarith only [hh]

theorem fitted_growth_factor_mono {l n : ℕ} (hl : 0<l) (hln : l≤n) :
    (((l:ℝ)+1)/(l:ℝ))^l≤(((n:ℝ)+1)/(n:ℝ))^n := by
  have hlR : (0:ℝ)<l := by exact_mod_cast hl
  have hnR : (0:ℝ)<n := by exact_mod_cast (hl.trans_le hln)
  have hlN : (l:ℝ)≤n := by exact_mod_cast hln
  have h := Real.exp_le_exp.mpr (fittedGrowthLog_mono (mem_Ioi.mpr hlR) (mem_Ioi.mpr hnR) hlN)
  unfold fittedGrowthLog at h
  rw [exp_nat_mul,exp_nat_mul,exp_log (by positivity : 0<1+(l:ℝ)⁻¹),
    exp_log (by positivity : 0<1+(n:ℝ)⁻¹)] at h
  have h₀ : (l:ℝ)+1=(1+(l:ℝ)⁻¹)*(l:ℝ) := by field_simp [hlR.ne']
  have h₁ : (n:ℝ)+1=(1+(n:ℝ)⁻¹)*(n:ℝ) := by field_simp [hnR.ne']
  rwa [h₀,h₁,mul_div_cancel_right₀ _ hlR.ne',mul_div_cancel_right₀ _ hnR.ne']

/-- Exact adjacent-order factorization for the binomial mass at its
own fitted mean. -/
theorem fitted_mass_step_factor {n k : ℕ} (hk : k<n) :
    let l := n-k
    fittedMass (n+1) k * ((((n:ℝ)+1)/(n:ℝ))^n) =
      fittedMass n k * ((((l:ℝ)+1)/(l:ℝ))^l) := by
  let l := n-k
  have hN : 0<n := by omega
  have hn : (0:ℝ)<n := by exact_mod_cast hN
  have hlN : 0<l := by dsimp [l]; omega
  have hl : (0:ℝ)<l := by exact_mod_cast hlN
  have hAdd : k+l=n := by dsimp [l]; omega
  have hSub : n+1-k=l+1 := by dsimp [l]; omega
  have hc0 := Nat.choose_mul_succ_eq n k
  rw [hSub] at hc0
  have hc : (n.choose k:ℝ)*((n:ℝ)+1)=((n+1).choose k:ℝ)*((l:ℝ)+1) := by exact_mod_cast hc0
  change fittedMass (n+1) k * ((((n:ℝ)+1)/(n:ℝ))^n) =
    fittedMass n k * ((((l:ℝ)+1)/(l:ℝ))^l)
  rw [fittedMass_rat (by omega : 0<n+1) (by omega : k≤n+1),fittedMass_rat hN hk.le]
  unfold modeNum modeDen
  rw [hSub]
  change (((n+1).choose k*k^k*(l+1)^(l+1):ℕ):ℝ)/(((n+1)^(n+1):ℕ):ℝ) *
    (((n:ℝ)+1)/(n:ℝ))^n =
      ((n.choose k*k^k*l^l:ℕ):ℝ)/((n^n:ℕ):ℝ)*(((l:ℝ)+1)/(l:ℝ))^l
  push_cast
  rw [div_pow,div_pow,pow_succ ((n:ℝ)+1) n,pow_succ ((l:ℝ)+1) l]
  have hn1 : (n:ℝ)+1≠0 := by positivity
  field_simp [hn.ne',hl.ne',hn1]
  linear_combination -hc

theorem fitted_mass_antitone_order {k m n : ℕ} (hk : k<m) (hmn : m≤n) :
    fittedMass n k≤fittedMass m k := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hN ih =>
    have hkN : k<n := hk.trans_le hN
    have hF := fitted_mass_step_factor hkN
    dsimp only at hF
    have hM0 : 0≤fittedMass n k := by unfold fittedMass; positivity
    have hV := fitted_growth_factor_mono (show 0<n-k by omega) (Nat.sub_le n k)
    have hP : 0<(((n:ℝ)+1)/(n:ℝ))^n := by
      have hn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
      positivity
    apply le_trans _ ih
    apply le_of_mul_le_mul_right _ hP
    rw [hF]
    exact mul_le_mul_of_nonneg_left hV hM0

#print axioms fitted_mass_antitone_order
end SharpKL
