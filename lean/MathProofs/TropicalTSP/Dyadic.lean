import MathProofs.TropicalTSP.Children

/-! Explicit bounds on dyadic intervals, with no unspecified constants. -/
noncomputable section
namespace TSP
variable {d k : ℕ}

lemma exponential (d : ℕ) : (256:ℝ)^d ≤ H d ^ 4 * 2^512 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hs : d ≤ 64
    · have hl : (256:ℝ)^d ≤ 2^512 := by
        rw [show (256:ℝ) = 2^8 by norm_num,← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      exact hl.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (H_ge _)))
    obtain ⟨q,hq,_,he⟩ := large_child (show 1 < d by omega)
    have hd : (64:ℝ) ≤ d := by exact_mod_cast (by omega : 64 ≤ d)
    have hh : 256^(d-q) * H q ^ 4 ≤ H d ^ 4 := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4096 by norm_num)
      rw [← mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show (4096:ℝ) ≤ (d:ℝ)^2 by nlinarith) (by positivity)) (by positivity)) he
    calc
      _ = (256:ℝ)^(d-q) * 256^q := by rw [← pow_add,Nat.sub_add_cancel hq.le]
      _ ≤ 256^(d-q) * (H q ^ 4 * 2^512) := mul_le_mul_of_nonneg_left (ih q hq) (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hh (by positivity)

theorem dyadic_lower (hd : 2^k ≤ d) :
    (256:ℝ)^d * 2^(k^2) ≤ H d ^ 4 * 2^(12*k+512) := by
  induction k generalizing d with
  | zero => simpa using exponential d
  | succ k ih =>
    have hk : 1 ≤ 2^k := Nat.one_le_pow k 2 (by decide)
    rw [pow_succ] at hd
    obtain ⟨q,hq,hq',he⟩ := large_child (show 1 < d by omega)
    have hd' : (2:ℝ)^k * 2 ≤ d := by exact_mod_cast hd
    have hl : (2:ℝ)^(2*k+1) ≤ (d:ℝ)^2 := by
      rw [pow_succ,mul_comm 2 k,pow_mul]
      exact le_trans (by nlinarith [sq_nonneg ((2:ℝ)^k)] :
        ((2:ℝ)^k)^2 * 2 ≤ (2^k * (2:ℝ))^2) (pow_le_pow_left₀ (by positivity) hd' _)
    calc
      _ = 2^(2*k+1) * 256^(d-q) * ((256:ℝ)^q * 2^(k^2)) := by
        rw [show (k+1)^2 = 2*k+1+k^2 by ring,pow_add]
        rw [mul_assoc _ ((256:ℝ)^(d-q)), ← mul_assoc ((256:ℝ)^(d-q)), ← pow_add (256:ℝ), Nat.sub_add_cancel hq.le]
        ring
      _ ≤ (d:ℝ)^2 * 256^(d-q) * (H q ^ 4 * 2^(12*k+512)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hl (by positivity))
          (ih (by omega)) (by positivity) (by positivity)
      _ ≤ 4096 * H d ^ 4 * 2^(12*k+512) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right he (by positivity)
      _ = _ := by
        rw [show 12*(k+1)+512 = 12+(12*k+512) by omega, pow_add _ 12,show (2:ℝ)^12=4096 by norm_num,mul_comm (4096:ℝ),mul_assoc]

theorem dyadic_upper (hd : 0 < d) (hu : d ≤ 2^k) :
    H d ^ 4 ≤ (256:ℝ)^d * 2^(k^2+12*k) := by
  induction k generalizing d with
  | zero =>
    rw [pow_zero] at hu
    rw [show d = 1 by omega,H_one]
    norm_num
  | succ k ih =>
    by_cases hs : d = 1
    · rw [hs,H_one,one_pow]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
    obtain ⟨q,hq,hq',he⟩ := balanced_child (show 1 < d by omega)
    have hb : (d:ℝ)^2 ≤ (2:ℝ)^(2*(k+1)) := by
      rw [mul_comm 2 (k+1),pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hu) _
    have ht : (16:ℝ)^d * 256^q ≤ 16 * 256^d := by
      rw [show (256:ℝ) = 16^2 by norm_num,← pow_mul,← pow_mul,← pow_add,
        ← pow_succ']
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at hu
    calc
      _ ≤ 16 * (d:ℝ)^2 * 16^d * ((256:ℝ)^q * 2^(k^2+12*k)) :=
        he.trans (mul_le_mul_of_nonneg_left (ih hq (by omega)) (by positivity))
      _ = 16 * (d:ℝ)^2 * (16^d * 256^q) * 2^(k^2+12*k) := by ring
      _ ≤ 16 * (2:ℝ)^(2*(k+1)) * (16 * 256^d) * 2^(k^2+12*k) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num))
          ht (by positivity) (by positivity)) (by positivity)
      _ = (256:ℝ)^d * 2^(8 + 2*(k+1) + (k^2+12*k)) := by
        rw [pow_add _ (8 + 2*(k+1)),pow_add _ 8]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply pow_le_pow_right₀ (by norm_num)
        nlinarith

end TSP
