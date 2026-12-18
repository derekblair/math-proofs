import SharpKLInwardWedgeTail
import SharpKLTwoCountBracket

namespace SharpKL
open Real Set

noncomputable def wedgePoissonRate (k q : ℝ) : ℝ := k*log (k/q)+q-k

theorem wedgePoissonRate_antitone {k q r : ℝ} (hq : 0<q) (hqr : q≤r) (hr : r≤k) :
    wedgePoissonRate k r≤wedgePoissonRate k q := by
  have hr0 := hq.trans_le hqr
  have hk0 := hr0.trans_le hr
  have hL := Real.log_le_sub_one_of_pos (show 0<q/r by positivity)
  rw [log_div hq.ne' hr0.ne'] at hL
  have h := mul_le_mul_of_nonneg_left hL hr0.le
  have he : r*(q/r-1)=q-r := by field_simp [hr0.ne']
  rw [he] at h
  have hM := Real.log_le_log hq hqr
  have hMore := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hM)
  unfold wedgePoissonRate
  rw [log_div hk0.ne' hr0.ne',log_div hk0.ne' hq.ne']
  nlinarith only [h,hMore]

private noncomputable def posLogGap (u : ℝ) : ℝ := log (1+u)-u+u^2/2

private theorem posLogGap_deriv {u : ℝ} (hu : 0≤u) :
    HasDerivAt posLogGap (u^2/(1+u)) u := by
  have hP : 0<1+u := by linarith only [hu]
  have h := (Real.hasDerivAt_log hP.ne').comp u ((hasDerivAt_const u (1:ℝ)).add (hasDerivAt_id u))
  have h' := (h.sub (hasDerivAt_id u)).add (((hasDerivAt_id u).pow 2).div_const 2)
  convert h' using 1
  · rfl
  · change u^2/(1+u) = (1+u)⁻¹*(0+1)-1+(2*u^(2-1)*1)/2
    norm_num
    field_simp [hP.ne']
    ring

theorem log_one_add_quadratic_lower {u : ℝ} (hu : 0≤u) :
    u-u^2/2 ≤ log (1+u) := by
  have hd : ∀ x ∈ Icc (0:ℝ) u, DifferentiableAt ℝ posLogGap x :=
    fun _ hx => (posLogGap_deriv hx.1).differentiableAt
  have hM : MonotoneOn posLogGap (Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    · intro x hx
      exact (hd x (interior_subset hx)).differentiableWithinAt
    · intro x hx
      have hx₀ : 0≤x := (show x∈Icc 0 u from interior_subset hx).1
      rw [(posLogGap_deriv hx₀).deriv]
      positivity
  have h := hM (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
  have h0 : posLogGap 0=0 := by norm_num [posLogGap]
  rw [h0] at h
  unfold posLogGap at h
  linarith only [h]

theorem wedge_binScore_interval {n k : ℕ} (hn : 0<n) (hk : 0<k) (hkn : k<n)
    {p : ℝ} (hp : 0<p) (hp₁ : p<1) (hq : (n:ℝ)*p≤k) :
    wedgePoissonRate (k:ℝ) ((n:ℝ)*p)≤binScore n k p ∧
    binScore n k p≤wedgePoissonRate (k:ℝ) ((n:ℝ)*p)+(k:ℝ)^2/(2*((n:ℝ)-(k:ℝ))) := by
  let q := (n:ℝ)*p
  let l := (n:ℝ)-(k:ℝ)
  let u := ((k:ℝ)-q)/l
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  have hl : 0<l := sub_pos.mpr (by exact_mod_cast hkn)
  have hq0 : 0<q := by dsimp [q]; positivity
  have hu : 0≤u := div_nonneg (sub_nonneg.mpr hq) hl.le
  have huu : l*u=(k:ℝ)-q := by dsimp [u]; field_simp [hl.ne']
  have hratio : 1+u=((n:ℝ)*(1-p))/l := by
    dsimp [u,l,q]
    field_simp [show (n:ℝ)-(k:ℝ)≠0 from hl.ne']
    ring
  have hLog : log (1+u)=log (n:ℝ)+log (1-p)-log l := by
    rw [hratio,log_div (by positivity : (n:ℝ)*(1-p)≠0) hl.ne',
      log_mul hnR.ne' (sub_pos.mpr hp₁).ne']
  have hFirst : log ((k:ℝ)/q)=log ((k:ℝ)/(n:ℝ))-log p := by
    unfold q
    rw [log_div hkR.ne' (by positivity : (n:ℝ)*p≠0),log_mul hnR.ne' hp.ne',
      log_div hkR.ne' hnR.ne']
    ring
  have hEq : binScore n k p=(k:ℝ)*log ((k:ℝ)/q)-l*log (1+u) := by
    unfold binScore scoreFun
    rw [Nat.cast_sub hkn.le]
    change (k:ℝ)*log ((k:ℝ)/(n:ℝ))+l*log (l/(n:ℝ))-(k:ℝ)*log p-l*log (1-p) = _
    rw [hFirst,hLog,log_div hl.ne' hnR.ne']
    ring
  have hLo := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (show 0<1+u by positivity)) hl.le
  have hHi := mul_le_mul_of_nonneg_left (log_one_add_quadratic_lower hu) hl.le
  have hQ : l*u^2/2≤(k:ℝ)^2/(2*l) := by
    have hsq : ((k:ℝ)-q)^2≤(k:ℝ)^2 := by
      simpa only [pow_two] using mul_self_le_mul_self (sub_nonneg.mpr hq)
        (sub_le_self (k:ℝ) hq0.le)
    have ex : l*u^2/2=((k:ℝ)-q)^2/(2*l) := by
      dsimp [u]
      field_simp [hl.ne']
    rw [ex]
    exact div_le_div_of_nonneg_right hsq (by positivity)
  change wedgePoissonRate (k:ℝ) q≤_ ∧ _≤wedgePoissonRate (k:ℝ) q+(k:ℝ)^2/(2*l)
  rw [hEq]
  unfold wedgePoissonRate
  constructor <;> nlinarith only [hLo,hHi,huu,hQ]

#print axioms wedge_binScore_interval
#print axioms wedgePoissonRate_antitone
end SharpKL
