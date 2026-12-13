import Mathlib

namespace MixedGapHighM

theorem rowBound (q S a b : ℝ) (hq : 0 ≤ q) (hs : 0 ≤ S)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hS : S ≤ 2*q-1)
    (hqa : a ≤ q^2-S) (hqb : b ≤ q^2-S) (hab : a*b ≤ S^2) :
    2*S+a+b ≤ q^2+4*q := by
  have h : a ≤ S ∨ b ≤ S := by
    by_contra! hn
    have h1 := mul_pos (sub_pos.mpr hn.1) (show 0 < b by linarith)
    have h2 := mul_nonneg hs (sub_nonneg.mpr (le_of_lt hn.2))
    nlinarith
  rcases h with h | h <;> linarith

theorem leadingRows (M q f b c : ℝ) (hM : 8192 ≤ M)
    (hq : 0 ≤ q) (hf : f ≤ q^2+4*q) (hMsum : M=f+b+c)
    (hb : b ≤ 2112) (hc : c ≤ 2112) : 61 < q := by
  by_contra! h
  have hsq : q^2 ≤ 61^2 := (sq_le_sq₀ hq (by norm_num)).mpr h
  nlinarith

theorem leadingRowsSecond (M q f b c : ℝ) (hM : 8192 ≤ M)
    (hq : 0 ≤ q) (hf : f ≤ q^2+4*q) (hMsum : M=f+b+c)
    (hb : b ≤ 1365) (hc : c ≤ 1365) : 71 < q := by
  by_contra! h
  have hsq : q^2 ≤ 71^2 := (sq_le_sq₀ hq (by norm_num)).mpr h
  nlinarith

theorem harmonicOffFirst (q r : ℝ) (hq : 61 < q) (hr : 0 < r)
    (h : 1/22 ≤ q⁻¹ + r⁻¹) : r < 35 := by
  by_contra! hn
  have h1 : q⁻¹ ≤ (61:ℝ)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by norm_num)).mpr hq.le
  have h2 : r⁻¹ ≤ (35:ℝ)⁻¹ :=
    (inv_le_inv₀ hr (by norm_num)).mpr hn
  linarith

theorem harmonicOffSecond (q r : ℝ) (hq : 71 < q) (hr : 0 < r)
    (h : 1/22 ≤ q⁻¹ + r⁻¹) : r < 32 := by
  by_contra! hn
  have h1 : q⁻¹ ≤ (71:ℝ)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by norm_num)).mpr hq.le
  have h2 : r⁻¹ ≤ (32:ℝ)⁻¹ :=
    (inv_le_inv₀ hr (by norm_num)).mpr hn
  linarith

theorem rowZeroPin (M S x y b c : ℝ) (hS : 0 < S) (hb : 0 ≤ b)
    (h1 : S+y+b ≤ M/3) (h2 : S+2*y+2*b-c ≤ x) (hprod : x*y ≤ S^2) :
    y+b ≤ M/9+max (2*b/3) (c/3) := by
  have h : y ≤ S/2+max 0 (c-2*b)/2 := by
    by_contra! hn
    have hx : 2*S < x := by
      have hmax := le_max_right (0:ℝ) (c-2*b)
      linarith
    have hy : S/2 < y := by
      have hmax := le_max_left (0:ℝ) (c-2*b)
      linarith
    have hy0 : 0 < y := by linarith
    have hA := mul_pos (sub_pos.mpr hx) hy0
    have hB := mul_pos hS (show 0 < 2*y-S by linarith)
    nlinarith
  rcases le_total 0 (c-2*b) with hp | hp
  · rw [max_eq_right hp] at h
    rw [max_eq_right (by linarith : 2*b/3 ≤ c/3)]
    linarith
  · rw [max_eq_left hp] at h
    rw [max_eq_left (by linarith : c/3 ≤ 2*b/3)]
    linarith

theorem lowCaseFinal (M b c y t : ℝ) (hM : 8192 ≤ M) (hb : b ≤ 1152)
    (hc : c ≤ 1152) (ht : t ≤ 12) (hy : y+b ≤ M/9+max (2*b/3) (c/3)) :
    y+b+t-2 < 5*M/24 := by
  have hmax : max (2*b/3) (c/3) ≤ 768 := max_le (by linarith) (by linarith)
  linarith

theorem highCaseFinal (M S0 S1 y t b c : ℝ) (hM : 8192 ≤ M)
    (hy : y ≤ (5/8)*(S0+1)) (ht : t ≤ (5/8)*(S1+1))
    (hb : b ≤ 11/5) (hc : c ≤ M/3) (h0 : S0+y+b ≤ M/3) (h1 : 2*S1+t ≤ c) :
    y+t+b-2 < 5*M/24 := by
  have hyb : y ≤ (5/13)*(M/3+1-b) := by linarith
  have htb : t ≤ (5/21)*(M/3+2) := by linarith
  linarith

theorem complementOneForbidden (M S a F : ℝ) (hM : 8192 ≤ M)
    (ha : a ≤ (13/8)*S+5/8) (hS : S+a ≤ M) (hF : F ≤ 11/5) :
    a+F < 2*M/3 := by linarith

theorem constants :
    (43/441:ℚ) < 1/10 ∧ 4*(43/441:ℚ) < (5/8)^2 ∧
    (141/4900:ℚ) < 1/32 ∧ (4*(32:ℚ)^2)/32 < 12^2 ∧
    (1/3:ℚ)*(1/5+1/3)=8/45 ∧ (8/45:ℚ)<5/24 := by norm_num

end MixedGapHighM
#print axioms MixedGapHighM.rowBound
#print axioms MixedGapHighM.rowZeroPin
#print axioms MixedGapHighM.lowCaseFinal
#print axioms MixedGapHighM.highCaseFinal
#print axioms MixedGapHighM.constants

namespace MixedGapHighM

theorem rowZeroFraction (M S x y b c : ℝ) (hS : 0 ≤ S) (hy : 0 ≤ y)
    (h1 : S+y+b ≤ M/3) (hM : M=2*S+x+y+b+c) (hc : c ≤ M/3)
    (hxy : x*y ≤ S^2) :
    (y+b)*(2*M/3-b) ≤ M^2/9 := by
  have hx : y+b ≤ x := by linarith
  have hprod : (y+b)*y ≤ x*y := mul_le_mul_of_nonneg_right hx hy
  have hsq : S^2 ≤ (M/3-y-b)^2 :=
    (sq_le_sq₀ hS (by linarith)).mpr (by linarith)
  nlinarith

theorem highCaseFinal2500 (M S0 S1 y t b c : ℝ) (hM : 2500 ≤ M)
    (hy : y ≤ (5/8)*(S0+1)) (ht : t ≤ (5/8)*(S1+1))
    (hb : b ≤ 11/5) (hc : c ≤ M/3) (h0 : S0+y+b ≤ M/3) (h1 : 2*S1+t ≤ c) :
    y+t+b-2 < 5*M/24 := by
  have hyb : y ≤ (5/13)*(M/3+1-b) := by linarith
  have htb : t ≤ (5/21)*(M/3+2) := by linarith
  linarith

theorem wrongPairAtTen (M S a F : ℝ) (hM : 2500 ≤ M)
    (ha : a ≤ (63/32)*S+31/32) (hS : S+a ≤ M) (hF : F ≤ 200/81) :
    a+F < 2*M/3 := by linarith

theorem lowCaseFinal2500 (M y b t : ℝ) (hM : 2500 ≤ M) (hb : b ≤ 252)
    (hn : 0 ≤ y+b) (ht : t ≤ 30) (hprod : (y+b)*(2*M/3-b) ≤ M^2/9) :
    y+b+t-2 < 5*M/24 := by
  have hcoef : (2/3-252/2500)*M ≤ 2*M/3-b := by linarith
  have hl := mul_le_mul_of_nonneg_left hcoef hn
  have hmul : (y+b)*((2/3-252/2500)*M) ≤ M^2/9 := hl.trans hprod
  have hpos : 0 < M := by linarith
  have he : (y+b)*((2/3-252/2500)*M) = ((2/3-252/2500)*(y+b))*M := by ring
  rw [he] at hmul
  have hmy : (2/3-252/2500)*(y+b) ≤ M/9 :=
    le_of_mul_le_mul_right (by simpa [pow_two, mul_div_assoc, mul_comm, mul_left_comm] using hmul) hpos
  linarith

theorem constants2500 :
    4*(19/81:ℚ) < (31/32)^2 ∧
    32^2+4*32 < (2/3:ℚ)*2500-480 ∧
    (1/32:ℚ)+1/15 < 1/10 ∧
    35^2+4*35 < (2/3:ℚ)*2500-285 ∧
    (1/35:ℚ)+1/14 = 1/10 ∧
    (1/35:ℚ)+1/60 < 1/22 ∧
    4*60^2*(69/1156:ℚ) < 30^2 ∧
    (1/9:ℚ)/(2/3-252/2500)+28/2500 < 5/24 := by norm_num

end MixedGapHighM
#print axioms MixedGapHighM.rowZeroFraction
#print axioms MixedGapHighM.highCaseFinal2500
#print axioms MixedGapHighM.wrongPairAtTen
#print axioms MixedGapHighM.lowCaseFinal2500
