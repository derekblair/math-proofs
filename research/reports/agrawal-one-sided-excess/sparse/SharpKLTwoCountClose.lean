import SharpKLTwoCountTilt

namespace SharpKL
open Real Set

private noncomputable def logGap2 (t : ℝ) : ℝ := t+t^2/(2*(1-t))+log (1-t)

private theorem logGap2_deriv {t : ℝ} (ht : t<1) :
    HasDerivAt logGap2 (t^2/(2*(1-t)^2)) t := by
  have hp : 0<1-t := sub_pos.mpr ht
  have h := (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)
  have hl := (Real.hasDerivAt_log hp.ne').comp t h
  have hd := ((hasDerivAt_id t).pow 2).div (h.const_mul 2) (by positivity)
  have ht' := ((hasDerivAt_id t).add hd).add hl
  convert ht' using 1
  · rfl
  · change t^2/(2*(1-t)^2) = 1+
      ((2:ℝ)*t^(2-1)*1*(2*(1-t))-t^2*(2*(0-1)))/(2*(1-t))^2+(1-t)⁻¹*(0-1)
    norm_num
    field_simp [hp.ne']
    ring

theorem neg_log_one_sub_le_second {t : ℝ} (h0 : 0≤t) (h1 : t<1) :
    -log (1-t) ≤ t+t^2/(2*(1-t)) := by
  have hD : ∀ x ∈ Icc (0:ℝ) t, DifferentiableAt ℝ logGap2 x := by
    intro x hx
    exact (logGap2_deriv (hx.2.trans_lt h1)).differentiableAt
  have hm : MonotoneOn logGap2 (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hD x hx).continuousAt.continuousWithinAt)
    · intro x hx
      exact (hD x (interior_subset hx)).differentiableWithinAt
    · intro x hx
      have hs : x ∈ Icc (0:ℝ) t := interior_subset hx
      rw [(logGap2_deriv (hs.2.trans_lt h1)).deriv]
      positivity
  have hh := hm (left_mem_Icc.mpr h0) (right_mem_Icc.mpr h0) h0
  have hz : logGap2 0=0 := by norm_num [logGap2,log_one]
  rw [hz] at hh
  unfold logGap2 at hh
  linarith only [hh]

private theorem score_one_le_endpoint {n : ℕ} (hn : 2≤n) {p : ℝ}
    (hp : 0<p) (hp' : p<1) (hq1 : 1≤(n:ℝ)*(1-p)) :
    binScore n (n-1) p ≤ binScore n n p := by
  let m := n-1
  have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hmR : (0:ℝ)<m := by exact_mod_cast (show 0<n-1 by omega)
  have hmnNat : m≤n := Nat.sub_le _ _
  have hmn : (m:ℝ)≤n := by exact_mod_cast hmnNat
  have he : (m:ℝ)=(n:ℝ)-1 := by dsimp [m]; rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
  have hP : log p≤0 := log_nonpos hp.le hp'.le
  have hQ : 0≤log ((n:ℝ)*(1-p)) := log_nonneg hq1
  have hR : log ((m:ℝ)/(n:ℝ))≤0 := log_nonpos (by positivity) ((div_le_one hnR).2 hmn)
  rw [endpoint_score (by omega : 0<n) p,one_failure_score hn hp hp']
  change (m:ℝ)*log ((m:ℝ)/((n:ℝ)*p))-log ((n:ℝ)*(1-p))≤_
  rw [show (m:ℝ)/((n:ℝ)*p)=((m:ℝ)/(n:ℝ))/p by ring,
    log_div (by positivity : ((m:ℝ)/(n:ℝ))≠0) hp.ne']
  have hL := mul_nonpos_of_nonneg_of_nonpos hmR.le hR
  nlinarith only [hL,hP,hQ,he]

theorem endpoint_score_le_in_close_strip {n : ℕ} (hn : 10≤n) {p : ℝ}
    (hp : 0<p) (hp' : p<1) (hq : (n:ℝ)*(1-p)≤11/8) :
    binScore n n p≤3/2 := by
  let u := 1-p
  have hu : 0<u := sub_pos.mpr hp'
  have hu1 : u<1 := by dsimp [u]; linarith only [hp]
  have hnR : (10:ℝ)≤n := by exact_mod_cast hn
  have huR : u≤11/80 := by
    have h := mul_le_mul_of_nonneg_right hnR hu.le
    change (n:ℝ)*u≤11/8 at hq
    linarith only [h,hq]
  have hLog := neg_log_one_sub_le_second hu.le hu1
  have hM := mul_le_mul_of_nonneg_left hLog (show (0:ℝ)≤n by positivity)
  have hEq : 1-u=p := by dsimp [u]; ring
  rw [hEq] at hM
  have hP : (69/80:ℝ)≤p := by dsimp [u] at huR; linarith only [huR]
  have hNum : (n:ℝ)*u*u≤(11/8:ℝ)*(11/80) := by
    change (n:ℝ)*u≤11/8 at hq
    exact mul_le_mul hq huR hu.le (by norm_num)
  have hSmall : (n:ℝ)*(u^2/(2*p))≤(121/1104:ℝ) := by
    rw [←mul_div_assoc, pow_two,←mul_assoc]
    apply (div_le_iff₀ (show 0<2*p by positivity)).2
    linarith only [hNum,hP]
  rw [endpoint_score (by omega : 0<n) p]
  change (n:ℝ)*u≤11/8 at hq
  linarith only [hM,hq,hSmall]

theorem two_count_close_tilt_to_one {n : ℕ} (hn : 10≤n) {p a : ℝ}
    (hp : 0<p) (hp' : p<1) (ha : 0≤a) (ha' : a≤1)
    (hq1 : 1≤(n:ℝ)*(1-p)) (hq : (n:ℝ)*(1-p)≤11/8) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a) ≤
      2*deriv (signedMoment n p) 0 := by
  have h0 := endpoint_score_le_in_close_strip hn hp hp' hq
  exact two_count_tilt_reduce_to_one (by omega) hp hp' (hq.trans (by norm_num))
    hq1 ha ha' h0 ((score_one_le_endpoint (by omega) hp hp' hq1).trans h0)

#print axioms neg_log_one_sub_le_second
#print axioms two_count_close_tilt_to_one
end SharpKL
