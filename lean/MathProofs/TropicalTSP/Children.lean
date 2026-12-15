import MathProofs.TropicalTSP.Binomial

/-! Fourth powers absorb both the square root in the binomial estimate
and the coefficient 1/4 in the logarithm of the optimum. -/
noncomputable section
namespace TSP

lemma H_ge (d : ℕ) : 1 ≤ H d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd : 1 < d
    · obtain ⟨p,hp,hl,e⟩ := H_split hd
      rw [e]
      exact one_le_mul_of_one_le_of_one_le
        (by exact_mod_cast (show 1 ≤ J d p from J_pos hp hl))
        (by linarith [ih p hl,ih (d-p) (by omega)])
    · unfold H
      rw [K,dite_eq_right hd]
      simp [unitPrice]

lemma H_nonneg (d : ℕ) : 0 ≤ H d := zero_le_one.trans (H_ge d)

lemma J_symm {p d : ℕ} (hp : 0 < p) (hl : p < d) : J d p = J d (d-p) := by
  have a := inverseDensity p (d-p) hp (by omega)
  have b := inverseDensity (d-p) p (by omega) hp
  rw [Nat.add_sub_of_le hl.le] at a
  rw [Nat.sub_add_cancel hl.le, mul_right_comm] at b
  exact Nat.mul_right_cancel (Nat.factorial_pos _)
    (Nat.mul_right_cancel (Nat.factorial_pos _) (a.trans b.symm))

lemma smaller_split {d : ℕ} (hd : 1 < d) :
    ∃ p, 0 < p ∧ 2*p ≤ d ∧ (J d p : ℝ) * H (d-p) ≤ H d := by
  obtain ⟨p,hp,hl,e⟩ := H_split hd
  rw [e]
  by_cases h : 2*p ≤ d
  · exact ⟨p,hp,h,mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (H_nonneg _))
      (by positivity)⟩
  refine ⟨d-p,by omega,by omega,?_⟩
  rw [← J_symm hp hl,Nat.sub_sub_self hl.le]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (H_nonneg _)) (by positivity)

theorem large_child {d : ℕ} (hd : 1 < d) :
    ∃ q, q < d ∧ d ≤ 2*q ∧
      (d:ℝ)^2 * 256^(d-q) * H q ^ 4 ≤ 4096 * H d ^ 4 := by
  obtain ⟨p,hp,hl,e⟩ := smaller_split hd
  refine ⟨d-p,by omega,by omega,?_⟩
  have hj : (d:ℝ) * 16^p ≤ 64 * (J d p : ℝ)^2 := by exact_mod_cast J_lower hp hl
  rw [Nat.sub_sub_self (by omega : p ≤ d)]
  calc
    _ = ((d:ℝ) * 16^p)^2 * H (d-p) ^ 4 := by
      rw [mul_pow,← pow_mul,mul_comm p, pow_mul]; norm_num
    _ ≤ (64 * (J d p : ℝ)^2)^2 * H (d-p) ^ 4 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hj _) (by positivity)
    _ = 4096 * ((J d p : ℝ) * H (d-p)) ^ 4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (by positivity) (H_nonneg _)) e _) (by norm_num)

theorem balanced_child {d : ℕ} (hd : 1 < d) :
    ∃ q, 0 < q ∧ 2*q ≤ d+1 ∧
      H d ^ 4 ≤ 16 * (d:ℝ)^2 * 16^d * H q ^ 4 := by
  let p := d/2
  obtain ⟨q,hq,hq',h⟩ : ∃ q, 0 < q ∧ 2*q ≤ d+1 ∧ H p + H (d-p) ≤ 2 * H q := by
    rcases le_total (H p) (H (d-p)) with h|h
    · exact ⟨d-p,by omega,by omega,by linarith⟩
    · exact ⟨p,by omega,by omega,by linarith⟩
  refine ⟨q,hq,hq',?_⟩
  have he := (H_le (d := d) (p := p) (by omega) (by omega)).trans
    (mul_le_mul_of_nonneg_left h (by positivity))
  have hj : (J d p : ℝ)^2 ≤ (d:ℝ) * 4^d := by exact_mod_cast J_upper hd
  calc
    _ ≤ ((J d p : ℝ) * (2 * H q))^4 := pow_le_pow_left₀ (H_nonneg _) he _
    _ = 16 * ((J d p : ℝ)^2)^2 * H q ^ 4 := by ring
    _ ≤ 16 * ((d:ℝ) * 4^d)^2 * H q ^ 4 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hj _) (by norm_num))
      (by positivity)
    _ = _ := by rw [mul_pow,← pow_mul,mul_comm d,pow_mul]; ring

end TSP
