namespace AgrawalIV1.JointCover
open Real

theorem rootLo_le_sqrt {q : ℚ} (hq : 0 ≤ q) :
    (rootLo q:ℝ) ≤ √(q:ℝ) := by
  let A := q.num.toNat*10^18
  let k := Nat.sqrt (A/q.den)
  have hk' : k^2*q.den ≤ A :=
    (Nat.mul_le_mul_right _ (Nat.sqrt_le' _)).trans (Nat.div_mul_le_self _ _)
  have hn : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have hd : 0 < (q.den:ℝ) := by exact_mod_cast q.den_pos
  have hhk : (k:ℝ)^2*(q.den:ℝ) ≤ (q.num:ℝ)*10^18 := by
    exact_mod_cast (by simpa [A,Int.toNat_of_nonneg hn] using (show
      ((k^2*q.den:ℕ):ℤ) ≤ ((A:ℕ):ℤ) by exact_mod_cast hk'))
  have hroot : (rootLo q:ℝ)=(k:ℝ)/10^9 := by
    unfold rootLo
    push_cast
    rfl
  rw [hroot]
  apply (le_sqrt (by positivity : 0 ≤ (k:ℝ)/10^9) (by exact_mod_cast hq)).2
  rw [Rat.cast_def]
  apply (le_div_iff₀ hd).2
  rw [div_pow,div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).2
  convert hhk using 1 <;> ring

theorem rootLo_pos_of_half_le {q : ℚ} (hq : 1/2 ≤ q) : 0 < rootLo q := by
  let A := q.num.toNat*10^18
  have hn : 0 ≤ q.num := Rat.num_nonneg.mpr (by linarith)
  have hd : 0 < (q.den:ℚ) := by exact_mod_cast q.den_pos
  have h := (le_div_iff₀ hd).1 (show (1/2:ℚ) ≤ (q.num:ℚ)/(q.den:ℚ) by
    have hb := Rat.cast_def (K:=ℚ) q
    have hq' : (q:ℚ) = (q.num:ℚ)/(q.den:ℚ) := by exact hb
    rwa [←hq'])
  have hh' : (q.den:ℚ) ≤ (q.num.toNat:ℚ)*10^18 := by
    have hc : (q.num.toNat:ℚ)=(q.num:ℚ) := by exact_mod_cast Int.toNat_of_nonneg hn
    rw [hc]
    linarith
  have hh : q.den ≤ A := by exact_mod_cast hh'
  have h1 : 1 ≤ A/q.den := (Nat.le_div_iff_mul_le q.den_pos).2 (by simpa using hh)
  have hk : 1 ≤ Nat.sqrt (A/q.den) := Nat.le_sqrt'.2 (by simpa using h1)
  unfold rootLo
  exact div_pos (by exact_mod_cast (show 0 < Nat.sqrt (A/q.den) by omega)) (by norm_num)

theorem recipRootHi_sound {q : ℚ} {s : ℝ} (hq : 1/2 ≤ q) (hs : (q:ℝ) ≤ s) :
    (√s)⁻¹ ≤ (recipRootHi q:ℝ) := by
  have hpr : (0:ℝ) < (rootLo q:ℝ) := by exact_mod_cast rootLo_pos_of_half_le hq
  have hnon : (0:ℚ) ≤ q := by linarith
  have hre := (rootLo_le_sqrt hnon).trans (sqrt_le_sqrt hs)
  simpa [recipRootHi] using inv_anti₀ hpr hre

#print axioms recipRootHi_sound
end AgrawalIV1.JointCover
