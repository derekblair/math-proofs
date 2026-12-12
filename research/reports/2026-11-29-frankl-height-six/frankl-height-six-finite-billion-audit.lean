import Mathlib

namespace FranklFiniteBillion

theorem feedbackConstants :
    (27:ℚ)^3/((999/1000)*20400) < 97/100 ∧
    (27:ℚ)^3/((999/1000)*(298/10000)) < 700000 ∧
    (2000:ℚ)/99 + (50*700000)/(1700000000:ℚ) < 2023/100 ∧
    (4999:ℚ)/5000 - 700000/1700000000 > 999/1000 ∧
    (2023/100:ℚ)^3/((999/1000)^2) < 8400 ∧
    (8400:ℚ)^2 < 2*(4999/5000)*1700000000 := by norm_num

theorem analyticConstants :
    (193000:ℚ)^2 < (47/10)^2*1700000000 ∧
    (22:ℚ) < (47/10)^2 ∧
    (21000:ℚ) - 10500^2/(193000+10500) > 20400 ∧
    (4999/5000:ℚ)*(4999/5000-1/1700000000) > 999/1000 ∧
    (47:ℚ)/(10*41230)+10500/1700000000 < 121/1000000 ∧
    (121/1000000:ℚ)/(192/10000-121/1000000) < 635/100000 ∧
    (66:ℚ)*(192/10000)-2145*(121/1000000)>1 ∧
    (6:ℚ)*(2001/1000)*(192/10000)<23052/100000 := by norm_num

theorem uniformPlaneGap (m : ℕ) (hm3 : 3 ≤ m) (hm65 : m ≤ 65) :
    let a : ℚ := m
    (2-1/1000000)*(a^2*(1-635/100000)^2/4-a*(1-635/100000)/2)
       > a*(a-1)/2*(1+121001/1000000000)-(a-1)*max (76948/100000) (192*a/10000) := by
  interval_cases m <;> norm_num

theorem onePlaneGap (n k p : ℚ) (hn : 1700000000 ≤ n)
    (hk : k ≤ 121*n/1000000) (hp : 76948*n/100000 ≤ p) :
    (2*n+40*n*k)/p < n/100 := by
  have hnn : 0 ≤ n := by linarith
  apply (div_lt_iff₀ (show 0 < p by linarith)).2
  nlinarith [mul_le_mul_of_nonneg_left hk hnn, mul_le_mul_of_nonneg_left hp hnn,
    mul_le_mul_of_nonneg_right hn hnn]

theorem twoPlaneGap (n e t : ℚ) (hn : 1700000000 ≤ n)
    (he : e ≤ 23052*n/100000) (ht : t ≤ 20*n) :
    n+2*e+2*(635/100000)*t+1 < 2*n-1 := by linarith

theorem coverProductGap (t : ℚ) (ht : 3399999999 ≤ t) :
    (1-635/100000)^2*t > 2 := by linarith

private theorem denMonotone (b a d S G H : ℚ) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hd : 0 ≤ d) (hA : a ≤ S) (hD : d ≤ G) (hi : b*S*G ≤ H) :
    b*a*d ≤ H := by
  have hS : 0 ≤ S := ha.trans hA
  calc
    b*a*d ≤ b*S*d := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hb) hd
    _ ≤ b*S*G := mul_le_mul_of_nonneg_left hD (mul_nonneg hb hS)
    _ ≤ H := hi

theorem feedbackElimination (n b s h t : ℚ) (hn : 1700000000 ≤ n)
    (hb : 0 ≤ b) (hbn : b ≤ n) (hh : 0 ≤ h) (ht : t ≤ 20*n)
    (hs : 4999*n/5000 < s) (hsprod : (999/1000)*n^2 ≤ s*(s-1))
    (hgap : 20400 ≤ s-b)
    (hi : b*(s*(s-1))*(s-b) ≤ h^3)
    (h7 : h ≤ 7*t/6 + 7*b/2)
    (h100 : h ≤ 100*t/99 + 50*b)
    (hfiber : 2*s ≤ b^2) : False := by
  have hn0 : 0 < n := by linarith
  have hn2 : 0 < n^2 := by positivity
  have hn3 : 0 < n^3 := by positivity
  have h27 : h ≤ 27*n := by linarith
  have hp27 : h^3 ≤ (27*n)^3 := by gcongr
  have hz1 := denMonotone b ((999/1000)*n^2) 20400 (s*(s-1)) (s-b)
    ((27*n)^3) hb (by positivity) (by norm_num) hsprod hgap (hi.trans hp27)
  have hz1' : ((999/1000)*20400*b)*n^2 ≤ (27^3*n)*n^2 := by nlinarith only [hz1]
  have hb1raw := (mul_le_mul_iff_left₀ hn2).mp hz1'
  have hb1 : b < 97*n/100 := by linarith
  have hgap2 : (298/10000)*n ≤ s-b := by linarith
  have hz2 := denMonotone b ((999/1000)*n^2) ((298/10000)*n) (s*(s-1)) (s-b)
    ((27*n)^3) hb (by positivity) (by positivity) hsprod hgap2 (hi.trans hp27)
  have hz2' : ((999/1000)*(298/10000)*b)*n^3 ≤ 27^3*n^3 := by nlinarith only [hz2]
  have hb2raw := (mul_le_mul_iff_left₀ hn3).mp hz2'
  have hb2 : b < 700000 := by linarith
  have h2023 : h ≤ (2023/100)*n := by linarith
  have hp2023 : h^3 ≤ ((2023/100)*n)^3 := by gcongr
  have hgap3 : (999/1000)*n ≤ s-b := by linarith
  have hz3 := denMonotone b ((999/1000)*n^2) ((999/1000)*n) (s*(s-1)) (s-b)
    (((2023/100)*n)^3) hb (by positivity) (by positivity) hsprod hgap3 (hi.trans hp2023)
  have hz3' : ((999/1000)^2*b)*n^3 ≤ (2023/100)^3*n^3 := by nlinarith only [hz3]
  have hb3raw := (mul_le_mul_iff_left₀ hn3).mp hz3'
  have hb3 : b < 8400 := by linarith
  have hs2 := mul_nonneg (show 0 ≤ 8400-b by linarith) (show 0 ≤ 8400+b by linarith)
  nlinarith only [hs2, hfiber, hn, hs]

end FranklFiniteBillion

#print axioms FranklFiniteBillion.feedbackConstants
#print axioms FranklFiniteBillion.analyticConstants
#print axioms FranklFiniteBillion.uniformPlaneGap
#print axioms FranklFiniteBillion.onePlaneGap
#print axioms FranklFiniteBillion.twoPlaneGap
#print axioms FranklFiniteBillion.coverProductGap

#print axioms FranklFiniteBillion.feedbackElimination
