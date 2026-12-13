import Mathlib

namespace FranklAt80000

/-- Algebraic conclusion of the projected triple count, given its exact
piecewise upper bounds. Coordinates b, h, s are normalized by n. -/
theorem blockContraction (n b h s z : ℚ)
    (hn : 80000 ≤ n) (hb : 0 < b) (hh : 0 < h)
    (hhmax : h ≤ 27.2) (hs : 0.9834 ≤ s)
    (hinc : (s-2*h/(b*n))^3*n/h^2 ≤ z)
    (huLarge : 0.92 ≤ b → z ≤ 102.4)
    (huMedium : 0.30 ≤ b → b < 0.92 → z ≤ 84)
    (huSmall : 0.005 ≤ b → b < 0.30 → z ≤ 39) :
    b < 0.005 := by
  have hn0 : 0 < n := by linarith
  have hnSq : 0 < h^2 := by positivity
  have hp : 0 < b*n := by positivity
  have low (b0 c u : ℚ) (hb0 : 0 < b0) (hc : 0 < c)
      (hc0 : c ≤ 0.9834-54.4/(b0*80000))
      (hu : u < c^3*80000/(27.2:ℚ)^2) (hb' : b0 ≤ b) :
      u < z := by
    have hnProd : b0*80000 ≤ b*n :=
      mul_le_mul hb' hn (by norm_num) hb.le
    have hfrac : 2*h/(b*n) ≤ 54.4/(b0*80000) := by
      apply (div_le_div_iff₀ hp (show 0 < b0*80000 by positivity)).mpr
      calc
        2*h*(b0*80000) ≤ 54.4*(b0*80000) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ 54.4*(b*n) := mul_le_mul_of_nonneg_left hnProd (by norm_num)
    have hgap : c ≤ s-2*h/(b*n) := by linarith
    have hx0 : 0 ≤ s-2*h/(b*n) := by linarith
    have hc3 : c^3 ≤ (s-2*h/(b*n))^3 := by gcongr
    have hnum : c^3*80000 ≤ (s-2*h/(b*n))^3*n :=
      mul_le_mul hc3 hn (by norm_num) (by positivity)
    have hden : h^2 ≤ (27.2:ℚ)^2 := by gcongr
    have hd : c^3*80000/(27.2:ℚ)^2 ≤ (s-2*h/(b*n))^3*n/h^2 := by
      apply (div_le_div_iff₀ (by norm_num) hnSq).mpr
      calc
        c^3*80000*h^2 ≤ c^3*80000*(27.2:ℚ)^2 :=
          mul_le_mul_of_nonneg_left hden (by positivity)
        _ ≤ (s-2*h/(b*n))^3*n*(27.2:ℚ)^2 :=
          mul_le_mul_of_nonneg_right hnum (by norm_num)
    exact hu.trans_le (hd.trans hinc)
  by_contra! hmin
  by_cases hL : 0.92 ≤ b
  · exact (not_lt_of_ge (huLarge hL)) (low 0.92 0.98265 102.4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hL)
  have hL' : b < 0.92 := lt_of_not_ge hL
  by_cases hm : 0.30 ≤ b
  · exact (not_lt_of_ge (huMedium hm hL')) (low 0.30 0.9811 84
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hm)
  have hm' : b < 0.30 := lt_of_not_ge hm
  exact (not_lt_of_ge (huSmall hmin hm')) (low 0.005 0.8474 39
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmin)

/-- After contraction to b < .005 n, the normalized 75-block upper
bound contradicts the cube of the sharp block-frequency lower bound. -/
theorem lastContradiction (n b h s t : ℚ)
    (hn : 80000 ≤ n) (hb : b < 0.005) (hh : 0 ≤ h)
    (hs : 0.9834 ≤ s) (ht : t ≤ 20.3)
    (h75 : h ≤ 75*t/74+75*b/2) (hcub : s^4*n/8 ≤ h^3) : False := by
  have hbound : h ≤ 20.77 := by linarith
  have hcu : h^3 ≤ (20.77:ℚ)^3 := by gcongr
  have hs0 : 0 ≤ s := by linarith
  have hs4 : (0.9834:ℚ)^4 ≤ s^4 := by gcongr
  have hmult := mul_le_mul hs4 hn (by norm_num) (by positivity : 0 ≤ s^4)
  have hnum : (20.77:ℚ)^3 < (0.9834:ℚ)^4*80000/8 := by norm_num
  linarith

theorem exactBoundary :
    (0.94:ℚ)*20.3-18 > 1 ∧
    (0.892:ℚ)*20.3-14 > 1 ∧
    (0.964:ℚ)-3/20.3 > 0.816 ∧
    (8:ℚ)/(0.272*0.063*0.008) < 59000 ∧
    (4:ℚ)/(0.408*0.126) < 80 ∧
    (2:ℚ)*(131/31)*(189/92)*2.001*150 < 5220 ∧
    (5220:ℚ)/80000+2*0.008 < 0.087 ∧
    (5220:ℚ)/80000+0.008 < 0.079 ∧
    (314:ℚ)/(0.033*0.4565*80000) < 0.261 ∧
    (0.826:ℚ)-9522/80000 > 0.70 ∧
    (0.033:ℚ)*0.70*80000/2 > 405 ∧
    (0.7:ℚ)^4*80000/8 > 13^3 ∧
    (7:ℚ)*20.3/6+7/2 < 27.2 ∧
    (4.7:ℚ)^2 > 22 ∧
    (282.8:ℚ)^2 < 80000 ∧
    (0.0166:ℚ)*4.7*282.8 > 22 ∧
    (42:ℚ)*0.651-861/80000 > 27.2 ∧
    (0.9834:ℚ)-(27.2-0.9834)/79 > 0.651 ∧
    (5.216:ℚ)^2 > 27.2 ∧
    (5.216:ℚ)+1/282.8 < 5.22 ∧
    (78:ℚ)+41*5.22^3/(0.92^2*282.8) < 102.4 ∧
    (27.2:ℚ)/(0.9834-0.92) < 430 ∧
    (78:ℚ)+41*430^3/(0.30^2*80000^2) < 84 ∧
    (27.2:ℚ)/(0.9834-0.30) < 40 ∧
    (2:ℚ)/(159999)+ (2*566)/(159999) < 0.0071 ∧
    (566:ℚ)^2 > 2*159999 ∧
    (0.70:ℚ)+(2/3)*0.70^2 > 1+(3/2)*0.0071+1/159999 ∧
    (4.7:ℚ)/282.8 < 0.01662 ∧
    (1:ℚ)-0.01662/(0.08-0.01662) > 0.70 ∧
    (0.08:ℚ)*3*2.001 < 1/2 := by
  norm_num

#print axioms blockContraction
#print axioms lastContradiction
#print axioms exactBoundary

end FranklAt80000
