import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A prime modulus in a polynomial window

`exists_prime_not_dvd`: a positive integer `M ≤ D! · 2^D` is not divisible by some prime `p`
with `D < p ≤ (32 (D + 1))^4`. The primes up to the cutoff have product (the primorial) above
`M · D!` by Chebyshev's lower bound for `θ`, while the primes up to `D` divide `D!`.

Ported from `TreedepthPrimeExistence.lean` in
`research/reports/2026-11-29-hasse-treedepth-hardness/` (PR #191), with `import Mathlib`
narrowed to the two modules it uses.
-/

namespace HasseTreedepth

/-- A concrete polynomial upper bound for an adequate prime modulus. -/
def cutoff (D : ℕ) : ℕ := (32 * (D + 1))^4

private theorem primorial_dvd_of_all (B N : ℕ)
    (h : ∀ p, p.Prime → p ≤ B → p ∣ N) :
    primorial B ∣ N := by
  unfold primorial
  apply Int.natCast_dvd_natCast.mp
  rw [Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro a ha b hb ne
    have aP := (Finset.mem_filter.mp ha).2
    have bP := (Finset.mem_filter.mp hb).2
    change IsCoprime (a : ℤ) (b : ℤ)
    exact (aP.coprime_iff_not_dvd.mpr
      (fun hd => ne ((Nat.prime_dvd_prime_iff_eq aP bP).mp hd))).isCoprime
  · intro a ha
    apply Int.natCast_dvd_natCast.mpr
    exact h a (Finset.mem_filter.mp ha).2
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha).1))

private theorem log_primorial_cutoff_large (D : ℕ) :
    2 * ((D : ℝ) + 1)^3 < Real.log (primorial (cutoff D) : ℝ) := by
  let b : ℝ := 32 * ((D : ℝ) + 1)
  have hb : 32 ≤ b := by
    dsimp [b]
    linarith [show 0 ≤ (D : ℝ) by positivity]
  have hb0 : 0 < b := by linarith
  have hb1 : 1 ≤ b := by linarith
  have hB : (cutoff D : ℝ) = b^4 := by push_cast [cutoff]; rfl
  have hB1 : (1 : ℝ) ≤ cutoff D := by
    rw [hB]
    exact one_le_pow₀ hb1
  have hl2 : (1/2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hu2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlog : Real.log (cutoff D : ℝ) ≤ 4*b := by
    rw [hB, Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos hb0]
  have hlogAdd : Real.log ((cutoff D : ℝ)+1) ≤ 1+4*b := by
    calc
      _ ≤ Real.log (2 * (cutoff D : ℝ)) :=
        Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + Real.log (cutoff D : ℝ) := by
        rw [Real.log_mul (by norm_num) (by linarith)]
      _ ≤ _ := by linarith
  have hsqrt : Real.sqrt (cutoff D : ℝ) = b^2 := by
    rw [hB, show b^4 = (b^2)^2 by ring, Real.sqrt_sq (by positivity)]
  have herror : 2 * Real.sqrt (cutoff D : ℝ) * Real.log (cutoff D : ℝ) ≤ 8*b^3 := by
    rw [hsqrt]
    calc
      _ ≤ 2 * b^2 * (4*b) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by ring
  have hmain : 16*b^3 ≤ (cutoff D : ℝ) * Real.log 2 := by
    calc
      _ = (32 : ℝ) * b^3 / 2 := by ring
      _ ≤ b^4 / 2 := by
        have hh := mul_le_mul_of_nonneg_right hb (show 0 ≤ b^3 by positivity)
        rw [show b*b^3 = b^4 by ring] at hh
        linarith
      _ = (cutoff D : ℝ) * (1/2) := by rw [hB]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl2.le (by positivity)
  have hsmall : 1+4*b ≤ b^3 := by
    have hsq : (5 : ℝ) ≤ b^2 := by nlinarith [sq_nonneg (b-32)]
    have hh := mul_le_mul_of_nonneg_right hsq hb0.le
    rw [show b^2*b = b^3 by ring] at hh
    linarith
  have hcmp : ((D : ℝ)+1)^3 ≤ b^3 := by
    apply pow_le_pow_left₀ (by positivity) _ 3
    dsimp [b]
    nlinarith [show 0 ≤ (D : ℝ) by positivity]
  have hc := Chebyshev.theta_ge (cutoff D)
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at hc
  linarith [show (0 : ℝ) < b^3 by positivity]

private theorem log_factorial_mul_bound (D M : ℕ) (hM : 0 < M)
    (hbound : M ≤ D.factorial * 2^D) :
    Real.log ((M * D.factorial : ℕ) : ℝ) ≤ 2*((D : ℝ)+1)^3 := by
  have hf : D.factorial ≤ (D+1)^D :=
    (Nat.factorial_le_pow D).trans (pow_le_pow_left' (by omega) D)
  have hub : M * D.factorial ≤ (2*(D+1)^2)^D := by
    calc
      _ ≤ (D.factorial * 2^D) * D.factorial := Nat.mul_le_mul_right _ hbound
      _ ≤ ((D+1)^D * 2^D) * (D+1)^D :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hf) hf
      _ = _ := by rw [pow_two, mul_pow, mul_pow]; ring
  have hm : 0 < M * D.factorial := Nat.mul_pos hM (Nat.factorial_pos _)
  calc
    _ ≤ Real.log (((2*(D+1)^2)^D : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hub)
    _ = (D : ℝ) * Real.log (2*((D : ℝ)+1)^2) := by push_cast; rw [Real.log_pow]
    _ ≤ (D : ℝ) * (2*((D : ℝ)+1)^2) := by
      have hh := Real.log_le_sub_one_of_pos (show 0 < 2*((D : ℝ)+1)^2 by positivity)
      exact mul_le_mul_of_nonneg_left (hh.trans (by linarith)) (by positivity)
    _ ≤ _ := by
      have hn : (D : ℝ) ≤ (D : ℝ)+1 := by linarith
      calc
        _ ≤ ((D : ℝ)+1) * (2*((D : ℝ)+1)^2) :=
          mul_le_mul_of_nonneg_right hn (by positivity)
        _ = _ := by ring

/-- A positive integer bounded by D!·2^D has a nondividing prime strictly
larger than D and below an explicit quartic bound. -/
theorem exists_prime_not_dvd (D M : ℕ) (hM : 0 < M)
    (hbound : M ≤ D.factorial * 2^D) :
    ∃ p : ℕ, p.Prime ∧ D < p ∧ p ≤ cutoff D ∧ ¬ p ∣ M := by
  by_contra! h
  have hdvd := primorial_dvd_of_all (cutoff D) (M * D.factorial) (by
    intro p prime hp
    by_cases hd : p ≤ D
    · exact dvd_mul_of_dvd_right (Nat.dvd_factorial prime.pos hd) _
    · exact dvd_mul_of_dvd_left (h p prime (lt_of_not_ge hd) hp) _)
  have hm : 0 < M * D.factorial := Nat.mul_pos hM (Nat.factorial_pos _)
  have hle : primorial (cutoff D) ≤ M * D.factorial := Nat.le_of_dvd hm hdvd
  have hlog := Real.log_le_log
    (show 0 < (primorial (cutoff D) : ℝ) by exact_mod_cast primorial_pos (cutoff D))
    (show (primorial (cutoff D) : ℝ) ≤ ((M * D.factorial : ℕ) : ℝ) by exact_mod_cast hle)
  exact (not_lt_of_ge (hlog.trans (log_factorial_mul_bound D M hM hbound)))
    (log_primorial_cutoff_large D)

end HasseTreedepth
