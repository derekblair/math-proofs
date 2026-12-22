import MathProofs.TropicalTSP.Dyadic
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Logarithms of the two dyadic estimates give the sharp quadratic
term with a linear error and an explicit absolute constant. -/
noncomputable section
namespace TSP
open Real Filter Asymptotics
variable {d : ℕ}

def errorTerm (d : ℕ) := logb 2 (H d) - 2*d - (logb 2 d)^2/4

lemma log_bound (hd : 0 < d) :
    |errorTerm d| ≤ 4 * logb 2 d + 129 := by
  let k := Nat.log 2 d
  have hb : (1:ℝ) < 2 := by norm_num
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have hh : 0 < H d := zero_lt_one.trans_le (H_ge d)
  have hl : 2^k ≤ d := Nat.pow_log_le_self _ hd.ne'
  have hu : d ≤ 2^(k+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) d).le
  have e := logb_self_eq_one hb
  have e' : logb 2 256 = 8 := by
    rw [show (256:ℝ) = 2^8 by norm_num,logb_pow,e]; norm_num
  have a := logb_le_logb_of_le hb (by positivity : 0 < (2:ℝ)^k) (show (2:ℝ)^k ≤ d by
    exact_mod_cast hl)
  have b := logb_le_logb_of_le hb hp (show (d:ℝ) ≤ 2^(k+1) by exact_mod_cast hu)
  have x := logb_le_logb_of_le hb (by positivity) (dyadic_lower hl)
  have y := logb_le_logb_of_le hb (by positivity) (dyadic_upper hd hu)
  rw [logb_mul (by positivity) (by positivity),logb_mul (by positivity) (by positivity)] at x
  rw [logb_mul (by positivity) (by positivity)] at y
  simp only [logb_pow,e,e',mul_one,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one] at a b x y
  norm_num at x y
  have i := pow_le_pow_left₀ (Nat.cast_nonneg k) a 2
  have j := pow_le_pow_left₀ ((Nat.cast_nonneg k).trans a) b 2
  unfold errorTerm
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]

theorem growth :
    ∃ E : ℕ → ℝ, E =O[atTop] (fun d : ℕ => logb 2 d) ∧
      ∀ d : ℕ, H d = 4^d * (2:ℝ)^((logb 2 d)^2/4 + E d) := by
  refine ⟨errorTerm,?_,?_⟩
  · apply isBigO_iff.mpr
    refine ⟨133,eventually_atTop.mpr ⟨2,fun d hd => ?_⟩⟩
    have hl := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ) ≤ d by exact_mod_cast hd)
    rw [logb_self_eq_one (by norm_num : (1:ℝ) < 2)] at hl
    simp only [Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le hl)]
    linarith [log_bound (show 0 < d by omega)]
  · intro d
    have he : (4:ℝ)^d = (2:ℝ)^(2*(d:ℝ)) := by
      rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,← Real.rpow_natCast]
      norm_num
    rw [he,← Real.rpow_add (by norm_num)]
    unfold errorTerm
    rw [show 2*(d:ℝ) + ((logb 2 d)^2/4 + (logb 2 (H d) - 2*d - (logb 2 d)^2/4)) =
      logb 2 (H d) by ring,Real.rpow_logb (by norm_num) (by norm_num)
        (zero_lt_one.trans_le (H_ge _))]

theorem eventually_four : ∀ᶠ d : ℕ in atTop, (4:ℝ)^d ≤ H d := by
  apply eventually_atTop.mpr
  refine ⟨2^32,fun d hd => ?_⟩
  have h := dyadic_lower hd
  have he : (256:ℝ)^d * 2^(12*32+512) ≤ H d ^ 4 * 2^(12*32+512) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (by decide : 12*32+512 ≤ 32^2)) (by positivity)).trans h
  have hh := le_of_mul_le_mul_right he (by positivity)
  rw [show (256:ℝ) = 4^4 by norm_num,← pow_mul,mul_comm 4 d,pow_mul] at hh
  exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (H_nonneg d) hh

end TSP
