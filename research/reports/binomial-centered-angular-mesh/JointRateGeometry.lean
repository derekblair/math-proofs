namespace AgrawalIV1.JointCover
open Real

theorem angular_rate_box {b : Box} {T r s : ℝ} (hT : 0 ≤ T)
    (hm : b.Mem r s) (hr : 0 ≤ b.rl) (hs : 0 ≤ b.sl)
    (hident : r+s=π*T/2) :
    0 ≤ (tLo b:ℝ) ∧ (tLo b:ℝ) ≤ T ∧ T ≤ (tHi b:ℝ) := by
  have hπlo : (3141592653/10^9:ℝ) ≤ π := by linarith [Real.pi_gt_d20]
  have hπhi : π ≤ (3141592654/10^9:ℝ) := by linarith [Real.pi_lt_d20]
  have hrl : (0:ℝ) ≤ b.rl := by exact_mod_cast hr
  have hsl : (0:ℝ) ≤ b.sl := by exact_mod_cast hs
  have hlo : (tLo b:ℝ)=2*((b.rl:ℝ)+b.sl)/(3141592654/10^9) := by
    unfold tLo piHi
    push_cast
    rfl
  have hhi : (tHi b:ℝ)=2*((b.rh:ℝ)+b.sh)/(3141592653/10^9) := by
    unfold tHi piLo
    push_cast
    rfl
  rw [hlo,hhi]
  refine ⟨by positivity,?_,?_⟩
  · apply (div_le_iff₀ (by norm_num)).2
    linarith only [hm.1,hm.2.2.1,hident,mul_le_mul_of_nonneg_right hπhi hT]
  · apply (le_div_iff₀ (by norm_num)).2
    linarith only [hm.2.1,hm.2.2.2,hident,mul_le_mul_of_nonneg_right hπlo hT]

theorem sample_floor_sound {b : Box} {n : ℕ} {T a : ℝ} (hn : 2 ≤ n)
    (ha : a ≤ 1/6) (hT : T^2=a*n) (ht : 0 ≤ (tLo b:ℝ)) (htT : (tLo b:ℝ) ≤ T) :
    nLow b ≤ n := by
  have he := pow_le_pow_left₀ ht htT 2
  have hN : (6:ℝ)*(tLo b:ℝ)^2 ≤ n := by
    rw [hT] at he
    have H := mul_le_mul_of_nonneg_right ha (show 0 ≤ (n:ℝ) by positivity)
    linarith
  have hq : (6:ℚ)*(tLo b)^2 ≤ n := by exact_mod_cast hN
  unfold nLow
  apply max_le hn
  apply Int.toNat_le.mpr
  exact Int.ceil_le.mpr (by exact_mod_cast hq)

theorem aBound_sound {b : Box} {n : ℕ} {a T : ℝ} (hn : nLow b ≤ n)
    (ha : 0 ≤ a) (ha' : a ≤ 1/6) (hT : T = √(a*n)) (hT' : T ≤ (tHi b:ℝ)) :
    √a ≤ (aBound b:ℝ) := by
  have hnl : 2 ≤ nLow b := le_max_left _ _
  have hnq : (1/2:ℚ) ≤ (nLow b:ℚ) := by
    have hc : (2:ℚ) ≤ nLow b := by exact_mod_cast hnl
    linarith
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hp : (0:ℝ) < (rootLo (nLow b:ℚ):ℝ) := by exact_mod_cast rootLo_pos_of_half_le hnq
  have hroot : (rootLo (nLow b:ℚ):ℝ) ≤ √(n:ℝ) := by
    apply (rootLo_le_sqrt (show (0:ℚ)≤(nLow b:ℚ) by positivity)).trans
    apply sqrt_le_sqrt
    exact_mod_cast hn
  unfold aBound
  rw [Rat.cast_min,Rat.cast_div]
  apply le_min
  · apply (sqrt_le_iff).2
    unfold rateCap
    push_cast
    constructor <;> norm_num
    linarith
  · apply (le_div_iff₀ hp).2
    refine (mul_le_mul_of_nonneg_left hroot (sqrt_nonneg a)).trans ?_
    rw [hT,sqrt_mul ha] at hT'
    exact hT'

#print axioms angular_rate_box
#print axioms sample_floor_sound
#print axioms aBound_sound
end AgrawalIV1.JointCover
