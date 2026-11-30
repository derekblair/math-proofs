namespace AgrawalIV1
open Real BinomialAngularKL
open scoped BigOperators

def LocalPoisson5600Guard : Prop := ∀ q a : ℝ, 0 < q → q ≤ 436 → 1/6 ≤ a → a ≤ 7/8 →
  ∃ u : ℝ, q ≤ u ∧ u ≤ 436 ∧ poissonTiltedHead q a ≤ coeff5600 u*rateBound a

theorem sparse_from_5600_of_local_head {n : ℕ} {p a : ℝ}
    (hn : 5600 ≤ n) (hp : 0 < p) (hp₂ : p ≤ 1/2)
    (hvar : (n:ℝ)*p*(1-p) ≤ 400) (ha : 1/6 ≤ a) (ha₁ : a ≤ 7/8)
    (hguard : LocalPoisson5600Guard) :
    ∑ k ∈ Finset.range (n+1), countMass n p k *
      exp ((1-a)*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)) ≤ rateBound a := by
  have hn₀ : 0 < n := by omega
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn₀
  have hp₁ : p < 1 := by linarith
  have ha₀ : 0 < a := by linarith
  have haU : a ≤ 1 := by linarith
  let q := (n:ℝ)*p
  have hq₀ : 0 < q := mul_pos hnr hp
  have hqn : q < (n:ℝ) := by
    unfold q
    simpa using mul_lt_mul_of_pos_left hp₁ hnr
  have haQ : q ≤ (n:ℝ)/2 := by
    unfold q
    linarith [mul_le_mul_of_nonneg_left hp₂ hnr.le]
  have hvar' : q*(1-q/(n:ℝ)) ≤ 400 := by
    unfold q
    rw [show (n:ℝ)*p/(n:ℝ)=p by field_simp [hnr.ne']]
    exact hvar
  have hqU := (sparse_intensity_caps hnr hq₀.le haQ hvar').1
  have hq436 : q ≤ 436 := sparse_intensity_cap_436 (by exact_mod_cast hn) hq₀.le haQ hvar'
  obtain ⟨u,hqu,hu,hP⟩ := hguard q a hq₀ hq436 ha ha₁
  let J := (1-eta5600 u)⁻¹
  have hJden : 0 < 1-eta5600 u := sub_pos.2 (eta5600_bounds (hq₀.le.trans hqu) hu).2
  have hJ : 0 ≤ J := inv_nonneg.2 hJden.le
  let f (k : ℕ) := countMass n p k * exp ((1-a)*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p))
  let S := Finset.range (n+1)
  have hs : S.filter (fun k : ℕ ↦ k < 1600) = Finset.range 1600 := by
    ext k
    simp only [S,Finset.mem_filter,Finset.mem_range]
    omega
  have hneg : S.filter (fun k : ℕ ↦ ¬ k < 1600) = S.filter (fun k : ℕ ↦ 1600 ≤ k) := by
    simp only [not_lt]
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun k : ℕ ↦ k < 1600) f
  rw [hs,hneg] at hsplit
  have htail := binomial_sparse_index_tail hn₀ hp hp₁ hqU ha haU
  have hhead : ∑ k ∈ Finset.range 1600, f k ≤ J*poissonTiltedHead q a := by
    unfold poissonTiltedHead
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hk₀ := Finset.mem_range.mp hk
    have hkn : k ≤ n := by omega
    have hkr : (k:ℝ) ≤ n := by exact_mod_cast hkn
    have h := tilted_count_eq_head (a:=a) hn₀ hkn hp hp₁
    change f k = selfMode k (n-k)*exp (-a*countKL (n:ℝ) k q) at h
    rw [h]
    have hn16 : (5600:ℝ) ≤ n := by exact_mod_cast hn
    have h1600 : (k:ℝ) ≤ 1600 := by exact_mod_cast hk₀.le
    have hRest : 0 < n-k := by omega
    have hPref := selfMode_le_poissonMode k (n-k) hRest
    rw [Nat.add_sub_of_le hkn,Nat.cast_sub hkn] at hPref
    have hF := compensated_factor_5600 hn16 (by positivity) h1600 hq₀ hqu hu ha
    let C := exp (-a*poissonDev ((n:ℝ)-k) ((n:ℝ)-q))
    let P := exp (-a*poissonDev (k:ℝ) q)
    have hC : 0 ≤ C := exp_nonneg _
    have hE : exp (-a*countKL (n:ℝ) (k:ℝ) q)=C*P := by
      unfold countKL C P
      rw [show -a*(poissonDev (k:ℝ) q+poissonDev ((n:ℝ)-k) ((n:ℝ)-q))=
        (-a*poissonDev ((n:ℝ)-k) ((n:ℝ)-q))+(-a*poissonDev (k:ℝ) q) by ring,exp_add]
    have hVal : selfMode k (n-k)*C ≤ J*poissonMode k := by
      have hBound := mul_le_mul_of_nonneg_right hPref hC
      refine hBound.trans ?_
      have hMul := mul_le_mul_of_nonneg_right hF (poissonMode_nonneg k)
      convert hMul using 1 <;> dsimp [C] <;> ring
    rw [hE,←mul_assoc]
    exact (mul_le_mul_of_nonneg_right hVal (show 0 ≤ P from exp_nonneg _)).trans_eq (by dsimp [P]; ring)
  change ∑ k ∈ S, f k ≤ _
  rw [← hsplit]
  change ∑ k ∈ S.filter (fun k : ℕ ↦ 1600 ≤ k), f k < _ at htail
  have hMain := hhead.trans (mul_le_mul_of_nonneg_left hP hJ)
  have he : J*(coeff5600 u*rateBound a)=(9999/10000:ℝ)*rateBound a := by
    dsimp [J,coeff5600]
    rw [←mul_assoc,←mul_assoc,inv_mul_cancel₀ hJden.ne',one_mul]
  rw [he] at hMain
  have hTarget := rateBound_one_le ha₀ haU
  have hSum := add_le_add hMain htail.le
  norm_num at hSum
  linarith only [hSum,hTarget]

#print axioms sparse_from_5600_of_local_head
end AgrawalIV1
