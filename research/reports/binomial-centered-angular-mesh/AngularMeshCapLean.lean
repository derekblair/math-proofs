namespace AgrawalIV1
open Real Set MeasureTheory intervalIntegral

theorem angularMeshError_antitone {m n : ℝ} (hm : 1 < m) (hmn : m ≤ n) :
    angularMeshError n ≤ angularMeshError m := by
  have ha0 : 0 ≤ sqrt (1/2:ℝ) := sqrt_nonneg _
  have ha1 : sqrt (1/2:ℝ) ≤ 1 := by
    simpa using sqrt_le_sqrt (show (1/2:ℝ)≤1 by norm_num)
  have hsub : Icc (sqrt (1/2:ℝ)) 1 ⊆ Icc (0:ℝ) 1 :=
    fun _ ht => ⟨ha0.trans ht.1,ht.2⟩
  have hnc := ((angularMesh_continuousOn (hm.trans_le hmn)).mono hsub).intervalIntegrable_of_Icc (μ:=volume) ha1
  have hmc := ((angularMesh_continuousOn hm).mono hsub).intervalIntegrable_of_Icc (μ:=volume) ha1
  apply mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ha1 hnc hmc ?_) (by positivity)
  intro t ht
  have ht1 : t ≤ 1 := ht.2
  have ht0 : 0 ≤ t := ha0.trans ht.1
  have hts : t^2 ≤ 1 := by nlinarith
  have hdiv := div_le_div_of_nonneg_left (sq_nonneg t) (show 0 < m by linarith) hmn
  unfold angularMeshIntegrand
  apply inv_anti₀ (sqrt_pos.2 ?_) (sqrt_le_sqrt (by linarith [hdiv]))
  apply sub_pos.2
  exact (div_lt_one (by linarith)).2 (hts.trans_lt hm)

theorem centeredRadius_two : centeredRadius 2 = π/12 := by
  have ha : sqrt (1/2:ℝ)=sin (π/4) := by
    rw [sin_pi_div_four]
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (by norm_num : 0 ≤ (1/2:ℝ)),div_pow,sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]
    norm_num
  unfold centeredRadius centerHalf centerAngle
  norm_num only [Nat.cast_ofNat]
  rw [ha,←sin_pi_div_six,arcsin_sin,arcsin_sin] <;> linarith [pi_pos]

theorem angularMeshError_le_uniform {n : ℕ} (hn : 2 ≤ n) :
    angularMeshError (n:ℝ) ≤ sqrt π/3 := by
  refine (angularMeshError_antitone (m:=2) (by norm_num) (by exact_mod_cast hn)).trans_eq ?_
  have H := centeredRadius_mesh (n:=2) le_rfl
  norm_num only [Nat.cast_ofNat] at H
  rw [←H,centeredRadius_two,sqrt_div (by norm_num : 0≤(4:ℝ)),show sqrt (4:ℝ)=2 by norm_num]
  have hp : sqrt π ≠ 0 := (sqrt_pos.2 pi_pos).ne'
  field_simp [hp]
  nlinarith [sq_sqrt pi_pos.le]

#print axioms angularMeshError_le_uniform
end AgrawalIV1
