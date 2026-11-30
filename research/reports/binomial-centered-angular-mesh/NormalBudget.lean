import Mathlib

open Real

namespace AgrawalIV1

/-- Scalar error after the local Gaussian estimate and the outside-window Chernoff bound. -/
noncomputable def normalError (s a c d : ℝ) : ℝ :=
  (c * sqrt a + d * a) / (10 * s ^ 2) + (52 / 45) / (s * sqrt a) +
    13 / (15 * s ^ 2) + 2 * exp (-(a * s ^ 2 / 24)) / sqrt a

private theorem expNeg_le_pow (z : ℝ) (hz : 0 ≤ z) :
    exp (-z) ≤ 1 / (1 + z / 32) ^ 32 := by
  have hbase : 0 < 1 + z / 32 := by linarith
  have hp : (1 + z / 32) ^ 32 ≤ (exp (z / 32)) ^ 32 :=
    pow_le_pow_left₀ hbase.le (by linarith [Real.add_one_le_exp (z / 32)]) _
  have he : (exp (z / 32)) ^ 32 = exp z := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he] at hp
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (pow_pos hbase _) hp

private theorem normalBox {s s0 a l h L U c d m : ℝ}
    (hs : s0 ≤ s) (hs0 : 0 < s0) (hm : 0 ≤ m) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hlo : l ≤ a) (hhi : a ≤ h) (hL : 0 < L) (hU : 0 ≤ U)
    (hL2 : L ^ 2 ≤ l) (hU2 : h ≤ U ^ 2)
    (hb : (c * U + d * h) / (10 * s0 ^ 2) + (52 / 45) / (s0 * L) +
      13 / (15 * s0 ^ 2) + 2 * (1 / (1 + (l * s0 ^ 2 / 24) / 32) ^ 32) / L
        ≤ m * (1 - U)) : normalError s a c d ≤ m * (1 - sqrt a) := by
  have hl : 0 < l := (sq_pos_of_pos hL).trans_le hL2
  have ha := hl.trans_le hlo
  have hsa : 0 < s := hs0.trans_le hs
  have hlower : L ≤ sqrt a := by
    nlinarith [Real.sq_sqrt ha.le, Real.sqrt_nonneg a, hL2.trans hlo]
  have hupper : sqrt a ≤ U := by
    nlinarith [Real.sq_sqrt ha.le, Real.sqrt_nonneg a, hhi.trans hU2]
  have hp : s0 ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hs0.le hs _
  have hss : 0 < sqrt a := hL.trans_le hlower
  have hgauss : (c * sqrt a + d * a) / (10 * s ^ 2) ≤
      (c * U + d * h) / (10 * s0 ^ 2) := by
    apply (div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hupper hc)
        (mul_le_mul_of_nonneg_left hhi hd)) (by positivity)).trans
    exact div_le_div_of_nonneg_left
      (add_nonneg (mul_nonneg hc hU) (mul_nonneg hd (ha.le.trans hhi)))
      (by positivity) (mul_le_mul_of_nonneg_left hp (by norm_num))
  have hcorr : (52 / 45) / (s * sqrt a) ≤ (52 / 45) / (s0 * L) :=
    div_le_div_of_nonneg_left (by norm_num) (mul_pos hs0 hL)
      (mul_le_mul hs hlower hL.le hsa.le)
  have hpeak : (13 : ℝ) / (15 * s ^ 2) ≤ 13 / (15 * s0 ^ 2) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left hp (by norm_num))
  have hz : 0 ≤ l * s0 ^ 2 / 24 := by positivity
  have hzle : l * s0 ^ 2 / 24 ≤ a * s ^ 2 / 24 := by
    exact div_le_div_of_nonneg_right (mul_le_mul hlo hp (sq_nonneg _) ha.le) (by norm_num)
  have hexp := (Real.exp_le_exp.mpr (neg_le_neg hzle)).trans (expNeg_le_pow _ hz)
  have htail : 2 * exp (-(a * s ^ 2 / 24)) / sqrt a ≤
      2 * (1 / (1 + (l * s0 ^ 2 / 24) / 32) ^ 32) / L := by
    apply (div_le_div_of_nonneg_left (by positivity) hL hlower).trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by norm_num)) hL.le
  have hm' : m * (1 - U) ≤ m * (1 - sqrt a) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left hupper 1) hm
  exact (add_le_add (add_le_add (add_le_add hgauss hcorr) hpeak) htail).trans (hb.trans hm')

set_option maxHeartbeats 1600000

/-- The normal-regime scalar budget, uniformly for all real standard deviations in this range. -/
theorem normal_budget_two_sided {s a : ℝ} (hs : 20 ≤ s) (ha : 1/6 ≤ a) (hb : a ≤ 7/8) :
    normalError s a 0 2 ≤ (1) * (1 - sqrt a) := by
  have box {l h L U : ℝ} (hl : l ≤ a) (hh : a ≤ h) (hL : 0 < L) (hU : 0 ≤ U)
      (hL2 : L ^ 2 ≤ l) (hU2 : h ≤ U ^ 2)
      (hc : (0 * U + 2 * h) / (10 * (20:ℝ) ^ 2) + (52 / 45) / (20 * L) +
        13 / (15 * (20:ℝ) ^ 2) + 2 * (1 / (1+(l * (20:ℝ) ^ 2 / 24) / 32)^32) / L ≤ (1) * (1-U)) :=
    normalBox hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl hh hL hU hL2 hU2 hc
  by_cases h0 : a ≤ 49/192
  · exact box (L := 5103/12500) (U := 50519/100000) ha h0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h1 : a ≤ 11/32
  · exact box (L := 25259/50000) (U := 58631/100000) (lt_of_not_ge h0).le h1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h2 : a ≤ 25/48
  · exact box (L := 5863/10000) (U := 72169/100000) (lt_of_not_ge h1).le h2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h3 : a ≤ 67/96
  · exact box (L := 9021/12500) (U := 41771/50000) (lt_of_not_ge h2).le h3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h4 : a ≤ 151/192
  · exact box (L := 83541/100000) (U := 88683/100000) (lt_of_not_ge h3).le h4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h5 : a ≤ 319/384
  · exact box (L := 44341/50000) (U := 18229/20000) (lt_of_not_ge h4).le h5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h6 : a ≤ 655/768
  · exact box (L := 11393/12500) (U := 92351/100000) (lt_of_not_ge h5).le h6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h7 : a ≤ 1327/1536
  · exact box (L := 1847/2000) (U := 23237/25000) (lt_of_not_ge h6).le h7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h8 : a ≤ 2671/3072
  · exact box (L := 92947/100000) (U := 46623/50000) (lt_of_not_ge h7).le h8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h9 : a ≤ 5359/6144
  · exact box (L := 18649/20000) (U := 46697/50000) (lt_of_not_ge h8).le h9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact box (L := 93393/100000) (U := 46771/50000) (lt_of_not_ge h9).le hb
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The normal-regime scalar budget, uniformly for all real standard deviations in this range. -/
theorem normal_budget_one_sided {s a : ℝ} (hs : 65 ≤ s) (ha : 1/37 ≤ a) (hb : a ≤ 7/8) :
    normalError s a 1 1 ≤ (1/2) * (1 - sqrt a) := by
  have box {l h L U : ℝ} (hl : l ≤ a) (hh : a ≤ h) (hL : 0 < L) (hU : 0 ≤ U)
      (hL2 : L ^ 2 ≤ l) (hU2 : h ≤ U ^ 2)
      (hc : (1 * U + 1 * h) / (10 * (65:ℝ) ^ 2) + (52 / 45) / (65 * L) +
        13 / (15 * (65:ℝ) ^ 2) + 2 * (1 / (1+(l * (65:ℝ) ^ 2 / 24) / 32)^32) / L ≤ (1/2) * (1-U)) :=
    normalBox hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl hh hL hU hL2 hU2 hc
  by_cases h0 : a ≤ 283/1184
  · exact box (L := 16439/100000) (U := 4889/10000) ha h0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h1 : a ≤ 267/592
  · exact box (L := 48889/100000) (U := 33579/50000) (lt_of_not_ge h0).le h1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact box (L := 67157/100000) (U := 46771/50000) (lt_of_not_ge h1).le hb
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

#print axioms normal_budget_two_sided
#print axioms normal_budget_one_sided

end AgrawalIV1
