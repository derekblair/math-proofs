

namespace AgrawalIV1
open Real Set Filter
open scoped Topology

theorem exp_negative_increment_scale {t c : ℝ} (hc : 1 ≤ c) :
    1-exp (-c*t) ≤ c*(1-exp (-t)) := by
  have hc0 : 0 < c := by linarith
  have h0 : 0 ≤ 1-1/c := by
    have hh : 1/c ≤ 1 := (div_le_iff₀ hc0).2 (by simpa using hc)
    linarith
  have h := convexOn_exp.2 (show (0:ℝ)∈Set.univ from trivial)
    (show -c*t∈Set.univ from trivial) h0 (by positivity : 0 ≤ 1/c)
    (show (1-1/c)+1/c=1 by ring)
  change exp ((1-1/c)*0+(1/c)*(-c*t)) ≤ (1-1/c)*exp 0+(1/c)*exp (-c*t) at h
  have he : (1-1/c)*0+(1/c)*(-c*t) = -t := by field_simp [hc0.ne'] <;> ring
  rw [he,exp_zero,mul_one] at h
  have H := mul_le_mul_of_nonneg_left h hc0.le
  have hh : c*(1-1/c+(1/c)*exp (-c*t))=c-1+exp (-c*t) := by field_simp [hc0.ne']
  rw [hh] at H
  linarith only [H]

theorem signed_tilt_transfer_scale {d D a c : ℝ} (hd : 0 ≤ d) (h₀ : d ≤ D) (h₁ : D ≤ c*d)
    (hc : 1 ≤ c) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    exp (-a*D)-exp (-D) ≤ c*(exp (-a*d)-exp (-d)) := by
  have h := signed_tilt_factorized_cap ha ha' (hd.trans h₀) h₀ h₁
  have he : exp (-a*d)-exp (-d)=exp (-a*d)*(1-exp (-(1-a)*d)) := by
    rw [mul_sub,← exp_add,show -a*d+-(1-a)*d= -d by ring,mul_one]
  rw [he]
  refine h.trans ?_
  have H := exp_negative_increment_scale (t:=(1-a)*d) hc
  rw [show -c*((1-a)*d)=-(1-a)*(c*d) by ring] at H
  have H' := mul_le_mul_of_nonneg_left H (exp_nonneg (-a*d))
  convert H' using 1 <;> ring

theorem poissonDev_fit_hasDerivAt {k q : ℝ} (hk : 0 ≤ k) (hq : 0 < q) :
    HasDerivAt (poissonDev k) (1-k/q) q := by
  rcases eq_or_lt_of_le hk with rfl | hk0
  · have he : poissonDev 0 = id := by funext t; simp [poissonDev]
    rw [he,zero_div,sub_zero]
    exact hasDerivAt_id q
  have H := (((hasDerivAt_log hq.ne').const_sub (log k)).const_mul k).sub_const k
  have J := H.add (hasDerivAt_id q)
  have hv : -(k*q⁻¹)+1 = 1-k/q := by ring
  have hR : HasDerivAt (fun t : ℝ => k*(log k-log t)-k+t) (1-k/q) q := by
    convert J using 1
    · funext t
      rfl
    · exact hv.symm.trans (by ring)
  apply hR.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hq] with t ht
  unfold poissonDev
  rw [log_div hk0.ne' (show 0<t from ht).ne']

theorem countKL_le_scaled_poissonDev {N M k q : ℝ}
    (hM : M<N) (hk : 0 ≤ k) (hkM : k ≤ M) (hq : 0<q) (hqM : q ≤ M) :
    countKL N k q ≤ (N/(N-M))*poissonDev k q := by
  have hN : 0<N := hq.trans_le (hqM.trans hM.le)
  have hNq : 0<N-q := sub_pos.mpr (hqM.trans_lt hM)
  have hNM : 0<N-M := sub_pos.mpr hM
  rcases eq_or_lt_of_le hk with rfl | hk0
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hN hNq)
    have H := mul_le_mul_of_nonneg_left hlog hN.le
    have he : N*(N/(N-q)-1)=N*q/(N-q) := by field_simp [hNq.ne'] <;> ring
    rw [he] at H
    unfold countKL poissonDev
    simp only [zero_div,zero_mul,zero_sub,sub_zero,zero_add]
    have hC : N*q/(N-q) ≤ N*q/(N-M) :=
      div_le_div_of_nonneg_left (by positivity) hNM (by linarith)
    have hEq : N/(N-M)*q=N*q/(N-M) := by ring
    rw [hEq]
    linarith only [H,hC]
  let F (t : ℝ) := (N/(N-M))*poissonDev k t - countKL N k t
  have diff (t : ℝ) (ht : 0<t) (htN : t<N) :
      HasDerivAt F (N*(M-t)*(t-k)/(t*(N-M)*(N-t))) t := by
    have H := ((poissonDev_fit_hasDerivAt hk0.le ht).const_mul (N/(N-M))).sub
      (countKL_hasDerivAt_fit (k:=k) ht htN)
    convert H using 1
    field_simp [ht.ne',hNM.ne',(sub_pos.mpr htN).ne']
    ring
  have hFk : F k=0 := by
    dsimp [F,countKL]
    simp [poissonDev_self]
  have g : 0 ≤ F q := by
    rcases le_total k q with h | h
    · have hm : MonotoneOn F (Icc k M) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · intro t ht
          exact (diff t (hk0.trans_le ht.1) (ht.2.trans_lt hM)).continuousAt.continuousWithinAt
        · intro t ht
          have ht' := interior_subset ht
          exact (diff t (hk0.trans_le ht'.1) (ht'.2.trans_lt hM)).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' := interior_subset ht
          rw [(diff t (hk0.trans_le ht'.1) (ht'.2.trans_lt hM)).deriv]
          exact div_nonneg
            (mul_nonneg (mul_nonneg hN.le (sub_nonneg.mpr ht'.2)) (sub_nonneg.mpr ht'.1))
            (by exact mul_nonneg (mul_nonneg (hk0.trans_le ht'.1).le hNM.le) (sub_nonneg.mpr (ht'.2.trans hM.le)))
      have H := hm (show k∈Icc k M from ⟨le_rfl,hkM⟩)
        (show q∈Icc k M from ⟨h,hqM⟩) h
      simpa only [hFk] using H
    · have hm : AntitoneOn F (Icc q k) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        · intro t ht
          exact (diff t (hq.trans_le ht.1) (ht.2.trans_lt (hkM.trans_lt hM))).continuousAt.continuousWithinAt
        · intro t ht
          have ht' := interior_subset ht
          exact (diff t (hq.trans_le ht'.1) (ht'.2.trans_lt (hkM.trans_lt hM))).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' := interior_subset ht
          rw [(diff t (hq.trans_le ht'.1) (ht'.2.trans_lt (hkM.trans_lt hM))).deriv]
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos
              (mul_nonneg hN.le (sub_nonneg.mpr (ht'.2.trans hkM))) (sub_nonpos.mpr ht'.2))
            (by exact mul_nonneg (mul_nonneg (hq.trans_le ht'.1).le hNM.le) (sub_nonneg.mpr (ht'.2.trans (hkM.trans hM.le))))
      have H := hm (show q∈Icc q k from ⟨le_rfl,h⟩)
        (show k∈Icc q k from ⟨h,le_rfl⟩) h
      simpa only [hFk] using H
  exact sub_nonneg.mp g

#print axioms exp_negative_increment_scale
#print axioms signed_tilt_transfer_scale
#print axioms countKL_le_scaled_poissonDev
end AgrawalIV1


namespace AgrawalIV1
open Real
open scoped BigOperators

theorem binomial_signed_poisson_term_transfer {n k : ℕ} {q a M : ℝ}
    (hq : 0 < q) (hqM : q ≤ M) (hkM : (k:ℝ) ≤ M) (hM : M < (n:ℝ))
    (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    tiltFitTerm (n:ℝ) k (selfMode k (n-k)) a q -
      tiltFitTerm (n:ℝ) k (selfMode k (n-k)) 1 q ≤
    (((n:ℝ)/((n:ℝ)-M))*sqrt ((n:ℝ)/((n:ℝ)-M))) *
      (poissonMode k*(exp (-a*poissonDev (k:ℝ) q)-exp (-poissonDev (k:ℝ) q))) := by
  let N : ℝ := n
  let c := N/(N-M)
  let d := poissonDev (k:ℝ) q
  let D := countKL N (k:ℝ) q
  have hN : 0 < N := hq.trans_le (hqM.trans hM.le)
  have hc0 : 0 < N-M := sub_pos.mpr hM
  have hcc : 1 ≤ c := (le_div_iff₀ hc0).2 (by linarith)
  have hkN : (k:ℝ) < N := hkM.trans_lt hM
  have hkNat : k < n := by exact_mod_cast (show (k:ℝ)<(n:ℝ) from hkN)
  have hqN : 0 < N-q := sub_pos.mpr (hqM.trans_lt hM)
  have hd : 0 ≤ d := poissonDev_nonneg (Nat.cast_nonneg _) hq
  have hdD : d ≤ D := le_add_of_nonneg_right (poissonDev_nonneg (sub_nonneg.mpr hkN.le) hqN)
  have hD := countKL_le_scaled_poissonDev hM (Nat.cast_nonneg k) hkM hq hqM
  have hG := signed_tilt_transfer_scale hd hdD hD hcc ha ha1
  have hE : 0 ≤ exp (-a*d)-exp (-d) :=
    sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith only [mul_nonneg (sub_nonneg.mpr ha1) hd]))
  have hm := selfMode_le_poissonMode k (n-k) (Nat.sub_pos_of_lt hkNat)
  have hns : k+(n-k)=n := Nat.add_sub_of_le hkNat.le
  have hnR : (k:ℝ)+((n-k:ℕ):ℝ)=N := by dsimp [N]; exact_mod_cast hns
  rw [hns] at hm
  have hK : N/((n-k:ℕ):ℝ) ≤ c := by
    dsimp [c]
    apply div_le_div_of_nonneg_left hN.le hc0
    rw [Nat.cast_sub hkNat.le]
    dsimp [N] at *
    linarith
  have hPm : 0 ≤ poissonMode k := by unfold poissonMode; positivity
  have hm' := hm.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hK) hPm)
  have hm0 : 0 ≤ selfMode k (n-k) := by unfold selfMode; positivity
  have H := (mul_le_mul_of_nonneg_left hG hm0).trans
    (mul_le_mul_of_nonneg_right hm' (mul_nonneg (by linarith : 0≤c) hE))
  unfold tiltFitTerm
  rw [←mul_sub,neg_one_mul]
  change selfMode k (n-k)*(exp (-a*D)-exp (-D)) ≤ (c*sqrt c)*(poissonMode k*(exp (-a*d)-exp (-d)))
  convert H using 1
  ring

#print axioms binomial_signed_poisson_term_transfer
end AgrawalIV1
