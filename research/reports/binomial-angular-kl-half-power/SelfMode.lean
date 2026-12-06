import Mathlib

open Real Stirling

/-- The Stirling correction ratio for a split into two positive counts. -/
theorem binomial_stirling_correction (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    stirlingSeq (k+l) / (stirlingSeq k * stirlingSeq l) ≤ 1 / √π := by
  have hπ : 0 < √π := sqrt_pos.2 pi_pos
  have Hk := sqrt_pi_le_stirlingSeq (Nat.ne_of_gt hk)
  have Hl := sqrt_pi_le_stirlingSeq (Nat.ne_of_gt hl)
  have hsk : 0 < stirlingSeq k := hπ.trans_le Hk
  have hsl : 0 < stirlingSeq l := hπ.trans_le Hl
  have hs : stirlingSeq (k+l) ≤ stirlingSeq k := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    have h := stirlingSeq'_antitone (show j ≤ j+l by omega)
    simpa [Function.comp_def, Nat.succ_eq_add_one, Nat.add_right_comm] using h
  calc
    _ ≤ stirlingSeq k / (stirlingSeq k * stirlingSeq l) :=
      div_le_div_of_nonneg_right hs (mul_pos hsk hsl).le
    _ = 1 / stirlingSeq l := by field_simp
    _ ≤ _ := one_div_le_one_div_of_le hπ Hl

private theorem factorial_over_pow (m : ℕ) (hm : 0 < m) :
    (m.factorial : ℝ) / (m : ℝ)^m =
      stirlingSeq m * √(2 * m : ℝ) / (Real.exp 1)^m := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  rw [stirlingSeq, div_pow]
  field_simp

/-- Binomial mass at its interior empirical-parameter mode, with the Stirling prefactor. -/
theorem binomial_self_mode_le (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    ((k+l).choose k : ℝ) * ((k : ℝ) / (k+l : ℕ))^k *
      ((l : ℝ) / (k+l : ℕ))^l ≤
    1 / √(2 * π * (k+l : ℕ) * ((k : ℝ) / (k+l : ℕ)) * ((l : ℝ) / (k+l : ℕ))) := by
  let n := k+l
  have hn : 0 < n := by dsimp [n]; omega
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  change (n.choose k : ℝ) * ((k : ℝ) / n)^k * ((l : ℝ) / n)^l ≤ _
  have hchoose : (n.choose k : ℝ) * (k.factorial : ℝ) * (l.factorial : ℝ) =
        (n.factorial : ℝ) := by
    exact_mod_cast (show n.choose k * k.factorial * l.factorial = n.factorial by
      simpa [n] using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k l))
  have hmass : (n.choose k : ℝ) * ((k : ℝ) / n)^k * ((l : ℝ) / n)^l =
      ((n.factorial : ℝ) / (n : ℝ)^n) /
        (((k.factorial : ℝ) / (k : ℝ)^k) * ((l.factorial : ℝ) / (l : ℝ)^l)) := by
    rw [div_pow, div_pow, show n = k+l from rfl, pow_add]
    field_simp
    dsimp [n] at hchoose
    rw [← hchoose]
  have hfact : ((n.factorial : ℝ) / (n : ℝ)^n) /
        (((k.factorial : ℝ) / (k : ℝ)^k) * ((l.factorial : ℝ) / (l : ℝ)^l)) =
      (stirlingSeq n / (stirlingSeq k * stirlingSeq l)) *
        (√(2*n : ℝ) / (√(2*k : ℝ) * √(2*l : ℝ))) := by
    rw [factorial_over_pow n hn, factorial_over_pow k hk, factorial_over_pow l hl,
      show (Real.exp 1)^n = (Real.exp 1)^k * (Real.exp 1)^l by rw [show n = k+l from rfl, pow_add]]
    have hs (m : ℕ) (hm : 0 < m) : 0 < stirlingSeq m :=
      (sqrt_pos.2 pi_pos).trans_le (sqrt_pi_le_stirlingSeq (Nat.ne_of_gt hm))
    have hsk := hs k hk
    have hsl := hs l hl
    field_simp
  rw [hmass, hfact]
  refine (mul_le_mul_of_nonneg_right (binomial_stirling_correction k l hk hl) (by positivity)).trans_eq ?_
  change 1 / √π * (√(2*n : ℝ) / (√(2*k : ℝ) * √(2*l : ℝ))) =
     1 / √(2 * π * n * ((k : ℝ) / n) * ((l : ℝ) / n))
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, div_pow, div_pow, mul_pow (√(2*k : ℝ)), div_pow]
  simp only [one_pow, sq_sqrt (by positivity : (0:ℝ) ≤ π),
    sq_sqrt (by positivity : (0:ℝ) ≤ 2 * n),
    sq_sqrt (by positivity : (0:ℝ) ≤ 2 * k),
    sq_sqrt (by positivity : (0:ℝ) ≤ 2 * l),
    sq_sqrt (by positivity : (0:ℝ) ≤ 2 * π * n * ((k : ℝ) / n) * ((l : ℝ) / n))]
  field_simp

#print axioms binomial_self_mode_le
