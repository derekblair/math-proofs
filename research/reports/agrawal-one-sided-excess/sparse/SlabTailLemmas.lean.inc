

namespace AgrawalIV1
open Real

theorem poissonDev_obs_mono_above {q x y : ℝ} (hq : 0 < q) (hx : q ≤ x) (hy : x ≤ y) :
    poissonDev x q ≤ poissonDev y q := by
  have hx0 := hq.trans_le hx
  have hy0 := hx0.trans_le hy
  have he : poissonDev y q-poissonDev x q = poissonDev y x+(y-x)*log (x/q) := by
    unfold poissonDev
    rw [log_div hy0.ne' hq.ne',log_div hx0.ne' hq.ne',log_div hy0.ne' hx0.ne']
    ring
  have hh : 0 ≤ poissonDev y x+(y-x)*log (x/q) :=
    add_nonneg (poissonDev_nonneg hy0.le hx0)
      (mul_nonneg (sub_nonneg.mpr hy) (Real.log_nonneg ((le_div_iff₀ hq).2 (by simpa using hx))))
  linarith only [he,hh]

theorem poissonDev_fit_mono_above {k x y : ℝ} (hk : 0 ≤ k) (hx : 0 < x) (hkx : k ≤ x)
    (hy : x ≤ y) : poissonDev k x ≤ poissonDev k y := by
  have hy0 := hx.trans_le hy
  rcases eq_or_lt_of_le hk with rfl | hk0
  · simp only [poissonDev,zero_div,zero_mul,zero_sub] at *
    linarith
  have hR : 0 ≤ y/x-1 := sub_nonneg.mpr ((le_div_iff₀ hx).2 (by simpa using hy))
  have H := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy0 hx)) hk0.le
  have K := mul_le_mul_of_nonneg_right hkx hR
  have hE : x*(y/x-1)=y-x := by field_simp [hx.ne']
  rw [hE] at K
  have h := H.trans K
  unfold poissonDev
  simp only [log_div hk0.ne' hx.ne',log_div hk0.ne' hy0.ne',log_div hy0.ne' hx.ne'] at h ⊢
  nlinarith only [h]

/-- Increasing both the total and the observed successes while fixing
the observed failures can only increase the deviance above the mean. -/
theorem countKL_fixed_failure_mono {q L K j : ℝ} (hq : 0<q) (hL : q≤L)
    (hK : L≤K) (hj : 0≤j) (hql : q < L+j) :
    countKL (L+j) L q ≤ countKL (K+j) K q := by
  unfold countKL
  rw [show L+j-L=j by ring,show K+j-K=j by ring]
  exact add_le_add (poissonDev_obs_mono_above hq hL hK)
    (poissonDev_fit_mono_above hj (sub_pos.mpr hql) (by linarith) (by linarith))

#print axioms countKL_fixed_failure_mono
end AgrawalIV1


namespace AgrawalIV1
open Real Set
open scoped BigOperators

noncomputable def topBlockMode (j : ℕ) : ℝ :=
  if j=0 then 1 else (3/5)/sqrt (j:ℝ)

theorem topBlockMode_nonneg (j : ℕ) : 0 ≤ topBlockMode j := by
  unfold topBlockMode
  split <;> positivity

theorem topBlockMode_covers {k j : ℕ} (h : j ≤ k) :
    selfMode k j ≤ topBlockMode j := by
  unfold topBlockMode
  split_ifs with H
  · subst j
    rw [selfMode_zero]
  · have hj := Nat.pos_of_ne_zero H
    have hk := hj.trans_le h
    simpa only [min_eq_right h] using selfMode_min_cap hk hj

theorem signed_fit_top_by_failures {n L R k : ℕ} {q a : ℝ}
    (hLk : L ≤ k) (hkn : k ≤ n) (hnR : n ≤ R) (hR : R < 2*L)
    (hq : 0 < q) (hqL : q < (L:ℝ)) (ha : 0 ≤ a) :
    tiltFitTerm (n:ℝ) k (selfMode k (n-k)) a q -
      tiltFitTerm (n:ℝ) k (selfMode k (n-k)) 1 q ≤
      topBlockMode (n-k) * exp (-a*countKL ((L:ℝ)+((n-k:ℕ):ℝ)) L q) := by
  have hj : n-k ≤ k := by omega
  have hLr : (L:ℝ)≤k := by exact_mod_cast hLk
  have he : (k:ℝ)+((n-k:ℕ):ℝ)=(n:ℝ) := by exact_mod_cast Nat.add_sub_of_le hkn
  have hqj : q < (L:ℝ)+((n-k:ℕ):ℝ) := hqL.trans_le (le_add_of_nonneg_right (by positivity))
  have hdev := countKL_fixed_failure_mono hq hqL.le hLr (Nat.cast_nonneg (n-k)) hqj
  rw [he] at hdev
  have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hdev (neg_nonpos.mpr ha))
  have hpt := mul_le_mul (topBlockMode_covers hj) hExp (exp_nonneg _) (topBlockMode_nonneg _)
  unfold tiltFitTerm
  exact (sub_le_self _ (by unfold selfMode; positivity)).trans hpt

theorem signed_fit_top_sum_by_failures {n L R : ℕ} {q a : ℝ}
    (hLn : L ≤ n) (hnR : n ≤ R) (hR : R<2*L)
    (hq : 0<q) (hqL : q<(L:ℝ)) (ha : 0≤a) :
    (∑ k ∈ (Finset.range (n+1)).filter (fun k : ℕ => L ≤ k),
      (tiltFitTerm (n:ℝ) k (selfMode k (n-k)) a q -
        tiltFitTerm (n:ℝ) k (selfMode k (n-k)) 1 q)) ≤
    ∑ j ∈ Finset.range (R-L+1), topBlockMode j*exp (-a*countKL ((L:ℝ)+(j:ℝ)) L q) := by
  classical
  let g (j : ℕ) := topBlockMode j*exp (-a*countKL ((L:ℝ)+(j:ℝ)) L q)
  have hh : (∑ k ∈ (Finset.range (n+1)).filter (fun k : ℕ => L ≤ k), g (n-k)) =
      ∑ j ∈ Finset.range (n-L+1), g j := by
    apply Finset.sum_bij (fun k _ => n-k)
    · intro k hk
      have H := Finset.mem_filter.1 hk
      have hkN := Finset.mem_range.1 H.1
      exact Finset.mem_range.2 (by omega)
    · intro k hk t ht he
      have hkN := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
      have htN := Finset.mem_range.1 (Finset.mem_filter.1 ht).1
      omega
    · intro j hj
      have hJ := Finset.mem_range.1 hj
      refine ⟨n-j,Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),by omega⟩,?_⟩
      omega
    · intro k _
      rfl
  refine (Finset.sum_le_sum fun k hk =>
    signed_fit_top_by_failures (Finset.mem_filter.1 hk).2
      (Nat.le_of_lt_succ (Finset.mem_range.1 (Finset.mem_filter.1 hk).1)) hnR hR hq hqL ha).trans ?_
  change (∑ k ∈ (Finset.range (n+1)).filter (fun k : ℕ => L ≤ k), g (n-k)) ≤
      ∑ j ∈ Finset.range (R-L+1), g j
  rw [hh]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    (fun j _ _ => mul_nonneg (topBlockMode_nonneg _) (exp_nonneg _))

#print axioms signed_fit_top_by_failures
#print axioms signed_fit_top_sum_by_failures
end AgrawalIV1
