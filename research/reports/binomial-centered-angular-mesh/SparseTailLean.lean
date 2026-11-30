
namespace AgrawalIV1
open Real BigOperators

private theorem poissonDev_decreases_left {y m M : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (hMy : M ≤ y) : poissonDev y M ≤ poissonDev y m := by
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  have hy : 0 < y := lt_of_lt_of_le hM hMy
  unfold poissonDev
  rw [Real.log_div hy.ne' hM.ne',Real.log_div hy.ne' hm.ne']
  have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hm hM)) hy.le
  rw [Real.log_div hm.ne' hM.ne'] at hh
  have he : y*(m/M-1)+M-m = (M-m)*(1-y/M) := by
    field_simp [hM.ne']
    ring
  have hyM : 1 ≤ y/M := (one_le_div hM).2 hMy
  have hnon : (M-m)*(1-y/M) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hmM) (sub_nonpos.mpr hyM)
  linarith

private theorem poissonDev_increases_right {m y z : ℝ} (hm : 0 < m)
    (hmy : m ≤ y) (hyz : y ≤ z) : poissonDev y m ≤ poissonDev z m := by
  have hy : 0 < y := lt_of_lt_of_le hm hmy
  have hz : 0 < z := lt_of_lt_of_le hy hyz
  have h₁ := poissonDev_nonneg hz.le hy
  have hlog : 0 ≤ log (y/m) := log_nonneg ((one_le_div hm).2 hmy)
  have h₂ := mul_nonneg (sub_nonneg.mpr hyz) hlog
  unfold poissonDev at *
  rw [Real.log_div hz.ne' hm.ne',Real.log_div hy.ne' hm.ne'] at *
  rw [Real.log_div hz.ne' hy.ne'] at h₁
  linarith

theorem sparse_poisson_large_count {k l : ℝ} (hk : 1600 ≤ k)
    (hl₀ : 0 < l) (hl : l ≤ 800) : 300 ≤ poissonDev k l := by
  have h₁ : poissonDev k 800 ≤ poissonDev k l :=
    poissonDev_decreases_left hl₀ hl (by linarith)
  have h₂ : poissonDev 1600 800 ≤ poissonDev k 800 :=
    poissonDev_increases_right (by norm_num) (by norm_num) hk
  suffices 300 ≤ poissonDev 1600 800 from this.trans (h₂.trans h₁)
  unfold poissonDev
  rw [show (1600:ℝ)/800=2 by norm_num]
  linarith [Real.log_two_gt_d9]

/-- Exact bound on the weight discarded by the finite middle-case census. -/
theorem binomial_sparse_index_tail {n : ℕ} {p a : ℝ} (hn : 0 < n)
    (hp : 0 < p) (hp₁ : p < 1) (hfit : (n:ℝ)*p ≤ 800)
    (ha : 1/6 ≤ a) (ha₁ : a ≤ 1) :
    ∑ k ∈ (Finset.range (n+1)).filter (fun k : ℕ ↦ 1600 ≤ k),
      BinomialAngularKL.countMass n p k *
        exp ((1-a)*((n:ℝ)*BinomialAngularKL.bernKL ((k:ℝ)/(n:ℝ)) p)) <
      (1/2:ℝ)^64 := by
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have ha₀ : 0 < a := by linarith
  have hpn : (n:ℝ)*p < n := by simpa using mul_lt_mul_of_pos_left hp₁ hnr
  have hs : (Finset.range (n+1)).filter (fun k : ℕ ↦ 1600 ≤ k) ⊆
      (Finset.range (n+1)).filter
        (fun k : ℕ ↦ 300 ≤ (n:ℝ)*BinomialAngularKL.bernKL ((k:ℝ)/(n:ℝ)) p) := by
    intro k hk
    obtain ⟨hk',h1600⟩ := Finset.mem_filter.mp hk
    have hkn : (k:ℝ)≤n := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk')
    have hkr : (1600:ℝ)≤k := by exact_mod_cast h1600
    have h := (sparse_poisson_large_count hkr (mul_pos hnr hp) hfit).trans
      (poissonDev_le_countKL hkn hpn)
    have he := countKL_eq_bernKL_formula (k:=(k:ℝ)) (l:=(n:ℝ)*p) hnr
    have he' : (n:ℝ)*p/(n:ℝ)=p := by field_simp [hnr.ne']
    rw [he'] at he
    exact Finset.mem_filter.mpr ⟨hk', he ▸ h⟩
  have hmass (k : ℕ) : 0 ≤ BinomialAngularKL.countMass n p k *
        exp ((1-a)*((n:ℝ)*BinomialAngularKL.bernKL ((k:ℝ)/(n:ℝ)) p)) :=
    mul_nonneg (BinomialAngularKL.countMass_nonneg n k hp.le hp₁.le) (exp_pos _).le
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun k _ _ ↦ hmass k)).trans_lt ?_
  exact (binomial_tilt_tail_le (L:=300) hn hp hp₁ ha₀ ha₁).trans_lt (middle_tail_rate ha)

#print axioms sparse_poisson_large_count
#print axioms binomial_sparse_index_tail
end AgrawalIV1


namespace AgrawalIV1
open Real BigOperators
open BinomialAngularKL

private theorem countMass_eq_mode_at_fit {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    countMass n ((k:ℝ)/(n:ℝ)) k = selfMode k (n-k) := by
  have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : 1-(k:ℝ)/(n:ℝ) = ((↑(n-k)):ℝ)/(n:ℝ) := by
    rw [Nat.cast_sub hk]
    field_simp [hnr]
  unfold countMass binMass selfMode
  rw [Nat.add_sub_of_le hk,he]

private theorem tilted_count_eq_head {n k : ℕ} {p a : ℝ} (hn : 0 < n)
    (hk : k ≤ n) (hp : 0 < p) (hp₁ : p < 1) :
    countMass n p k * exp ((1-a)*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)) =
      selfMode k (n-k) * exp (-a * countKL (n:ℝ) k ((n:ℝ)*p)) := by
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hfit : (n:ℝ)*p/(n:ℝ)=p := by field_simp [hnr.ne']
  have hnat := Nat.add_sub_of_le hk
  have hcast : (k:ℝ)+(↑(n-k):ℝ)=(n:ℝ) := by exact_mod_cast hnat
  have h := binomial_tilt p (1-a) k (n-k) hp hp₁ (by rwa [hnat])
  dsimp only at h
  rw [hcast] at h
  change countMass n p k * exp ((1-a)*(n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p) =
    countMass n ((k:ℝ)/(n:ℝ)) k * exp (-(1-(1-a))*(n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p) at h
  rw [countMass_eq_mode_at_fit hn hk] at h
  have he := countKL_eq_bernKL_formula (k:=(k:ℝ)) (l:=(n:ℝ)*p) hnr
  rw [hfit] at he
  change countKL (n:ℝ) ↑k ((n:ℝ)*p) = (n:ℝ)*bernKL (↑k/(n:ℝ)) p at he
  rw [he,
    show (1-a)*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p) =
      (1-a)*(n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p by ring,
    show -a*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p) =
      -(1-(1-a))*(n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p by ring]
  exact h

/-- End-to-end finite-block estimate for the literal two-sided moment.
Only directed numerical evaluation of the right-hand side remains. -/
theorem binomial_middle_le_block {n L N : ℕ} {p a a₀ l u : ℝ}
    (hn : 0 < n) (hL : L ≤ n) (hN : n ≤ N) (hp : 0 < p) (hp₁ : p < 1)
    (hfit : (n:ℝ)*p ≤ 800) (hlp : l ≤ (n:ℝ)*p) (hpu : (n:ℝ)*p ≤ u) (huN : u < (N:ℝ))
    (ha₀ : 0 ≤ a₀) (hal : a₀ ≤ a) (ha : 1/6 ≤ a) (ha₁ : a ≤ 1) :
    ∑ k ∈ Finset.range (n+1), countMass n p k *
      exp ((1-a)*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)) ≤
    (∑ k ∈ Finset.range (min N 1599 + 1), selfModeCap L k *
      exp (-a₀ * countKL (N:ℝ) k (max l (min (k:ℝ) u)))) + (1/2:ℝ)^64 := by
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hpn : (n:ℝ)*p < n := by simpa using mul_lt_mul_of_pos_left hp₁ hnr
  let f (k : ℕ) := countMass n p k * exp ((1-a)*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p))
  let S := Finset.range (n+1)
  have hS : S.filter (fun k : ℕ ↦ k < 1600) = Finset.range (min n 1599 + 1) := by
    ext k
    simp only [S,Finset.mem_filter,Finset.mem_range]
    omega
  have hneg : S.filter (fun k : ℕ ↦ ¬k<1600) = S.filter (fun k : ℕ ↦ 1600≤k) := by
    simp only [not_lt]
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun k : ℕ ↦ k<1600) f
  rw [hS,hneg] at hsplit
  have hhead :
      ∑ k ∈ Finset.range (min n 1599 + 1), f k =
      ∑ k ∈ Finset.range (min n 1599 + 1),
        selfMode k (n-k) * exp (-a * countKL (n:ℝ) k ((n:ℝ)*p)) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact tilted_count_eq_head hn (hkn.trans (min_le_left _ _)) hp hp₁
  have hb := finite_head_le_block (B:=1599) hL hN (mul_pos hnr hp) hpn hlp hpu huN ha₀ hal
  have ht := binomial_sparse_index_tail hn hp hp₁ hfit ha ha₁
  change ∑ k ∈ S.filter (fun k : ℕ ↦ 1600≤k), f k < _ at ht
  change ∑ k ∈ S, f k ≤ _
  rw [← hsplit,hhead]
  exact add_le_add hb ht.le

#print axioms binomial_middle_le_block
end AgrawalIV1
