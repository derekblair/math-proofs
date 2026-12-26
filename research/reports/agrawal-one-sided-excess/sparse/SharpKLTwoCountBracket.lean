import SharpKLTwoCountClose

namespace SharpKL
open Real Set

private noncomputable def logGapLower (t : ℝ) : ℝ := -log (1-t)-t-t^2/2

private theorem logGapLower_deriv {t : ℝ} (ht : t<1) :
    HasDerivAt logGapLower (t^2/(1-t)) t := by
  have hp : 0<1-t := sub_pos.mpr ht
  have h := (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)
  have hl := (Real.hasDerivAt_log hp.ne').comp t h
  have hd := (((hasDerivAt_id t).pow 2).div_const 2)
  have ht' := (hl.neg.sub (hasDerivAt_id t)).sub hd
  convert ht' using 1
  · rfl
  · change t^2/(1-t) = -((1-t)⁻¹*(0-1))-1-(2*t^(2-1)*1)/2
    norm_num
    field_simp [hp.ne']
    ring

theorem neg_log_one_sub_ge_second {t : ℝ} (h0 : 0≤t) (h1 : t<1) :
    t+t^2/2 ≤ -log (1-t) := by
  have hD : ∀ x ∈ Icc (0:ℝ) t, DifferentiableAt ℝ logGapLower x := by
    intro x hx
    exact (logGapLower_deriv (hx.2.trans_lt h1)).differentiableAt
  have hm : MonotoneOn logGapLower (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hD x hx).continuousAt.continuousWithinAt)
    · intro x hx
      exact (hD x (interior_subset hx)).differentiableWithinAt
    · intro x hx
      have hs : x ∈ Icc (0:ℝ) t := interior_subset hx
      rw [(logGapLower_deriv (hs.2.trans_lt h1)).deriv]
      exact div_nonneg (sq_nonneg _) (sub_nonneg.mpr (hs.2.trans h1.le))
  have hh := hm (left_mem_Icc.mpr h0) (right_mem_Icc.mpr h0) h0
  have hz : logGapLower 0=0 := by norm_num [logGapLower,log_one]
  rw [hz] at hh
  unfold logGapLower at hh
  linarith only [hh]

theorem two_count_slope_bracket_scalar {q x : ℝ}
    (hq : 1≤q) (hq' : q≤2) (hx : 0≤x) (hx' : x≤q/10) :
    0≤(q-1)*(q-1-log q)+x*(1-q/2-q*x/2) := by
  have hpos : 0<q := by linarith only [hq]
  have hL : 0≤q-1-log q := by linarith only [log_le_sub_one_of_pos hpos]
  by_cases hs : q≤3/2
  · have hX : x≤3/20 := by linarith only [hx',hs]
    have hQX : q*x≤(3/2)*(3/20) := mul_le_mul hs hX hx (by norm_num)
    have hh : 0≤1-q/2-q*x/2 := by linarith only [hs,hQX]
    exact add_nonneg (mul_nonneg (by linarith only [hq]) hL) (mul_nonneg hx hh)
  have hS : (3/2:ℝ)≤q := le_of_not_ge hs
  have hExp : (3/2:ℝ)≤exp (5/12) :=
    (by norm_num : (3/2:ℝ)≤1+5/12+(5/12)^2/2).trans
      (quadratic_le_exp_of_nonneg (by norm_num))
  have ha := Real.log_le_log (by norm_num : (0:ℝ)<3/2) hExp
  rw [log_exp] at ha
  have hb := log_le_sub_one_of_pos (show 0<q/(3/2) by positivity)
  rw [log_div hpos.ne' (by norm_num)] at hb
  have hLc : (1/12:ℝ)≤q-1-log q := by linarith only [hS,ha,hb]
  have hLC : (1/24:ℝ)≤(q-1)*(q-1-log q) := by
    have h := mul_le_mul (show (1/2:ℝ)≤q-1 by linarith only [hS]) hLc
      (by norm_num : (0:ℝ)≤1/12) (by linarith only [hq])
    linarith only [h]
  have hX : x≤1/5 := by linarith only [hx',hq']
  have hXX : x*x≤(1/5)*(1/5) := mul_le_mul hX hX hx (by norm_num)
  have hQXX : q*(x*x)≤2*((1/5)*(1/5)) := mul_le_mul hq' hXX (mul_nonneg hx hx) (by norm_num)
  have hMid := mul_nonneg hx (show 0≤1-q/2 by linarith only [hq'])
  nlinarith only [hQXX,hMid,hLC]

theorem two_count_slope_bracket_score {n : ℕ} (hn : 10≤n) {p : ℝ}
    (hp : 0<p) (hp' : p<1)
    (hq : 1≤(n:ℝ)*(1-p)) (hq' : (n:ℝ)*(1-p)≤2) :
    0≤p*(binScore n n p-1)+((n:ℝ)*(1-p)-1)*(binScore n (n-1) p-1) := by
  let x := 1-p
  let q := (n:ℝ)*x
  let m := n-1
  have hx : 0≤x := by dsimp [x]; linarith only [hp']
  have hx1 : x<1 := by dsimp [x]; linarith only [hp]
  have h10 : (10:ℝ)≤n := by exact_mod_cast hn
  have hN : (0:ℝ)<n := by linarith only [h10]
  have hm : (0:ℝ)<m := by exact_mod_cast (show 0<n-1 by omega)
  have hM : (m:ℝ)=(n:ℝ)-1 := by dsimp [m]; rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
  have hx' : x≤q/10 := by
    change x≤((n:ℝ)*x)/10
    have h := mul_le_mul_of_nonneg_right h10 hx
    linarith only [h]
  have h0 : q+q*x/2≤binScore n n p := by
    have h := mul_le_mul_of_nonneg_left (neg_log_one_sub_ge_second hx hx1) hN.le
    rw [show 1-x=p by dsimp [x]; ring] at h
    rw [endpoint_score (by omega : 0<n) p]
    dsimp [q]
    linarith only [h]
  have h1 : q-1-log q ≤ binScore n (n-1) p := by
    have h := log_le_sub_one_of_pos (show 0<(n:ℝ)*p/(m:ℝ) by positivity)
    rw [log_div (by positivity : (n:ℝ)*p≠0) hm.ne'] at h
    have hL := mul_le_mul_of_nonneg_left h hm.le
    have he : (m:ℝ)*((n:ℝ)*p/(m:ℝ)-1)=(n:ℝ)*p-(m:ℝ) := by field_simp [hm.ne']
    rw [he,hM] at hL
    rw [one_failure_score (by omega) hp hp']
    change q-1-log q ≤ (m:ℝ)*log ((m:ℝ)/((n:ℝ)*p))-log q
    rw [log_div hm.ne' (by positivity : (n:ℝ)*p≠0)]
    dsimp [q,x]
    rw [hM]
    linarith only [hL]
  have hA := mul_le_mul_of_nonneg_left (sub_le_sub_right h0 1) hp.le
  change 1≤q at hq
  change q≤2 at hq'
  have hB := mul_le_mul_of_nonneg_left (sub_le_sub_right h1 1) (sub_nonneg.mpr hq)
  change 0≤p*(binScore n n p-1)+(q-1)*(binScore n (n-1) p-1)
  calc
    _ ≤ (q-1)*(q-1-log q)+x*(1-q/2-q*x/2) := two_count_slope_bracket_scalar hq hq' hx hx'
    _ = p*(q+q*x/2-1)+(q-1)*(q-1-log q-1) := by
      rw [show p=1-x by dsimp [x]; ring]
      ring
    _ ≤ _ := add_le_add hA hB

#print axioms neg_log_one_sub_ge_second
#print axioms two_count_slope_bracket_scalar
#print axioms two_count_slope_bracket_score
end SharpKL
