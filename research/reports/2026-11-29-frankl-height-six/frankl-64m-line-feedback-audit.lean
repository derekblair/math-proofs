import Mathlib
namespace FranklLineAtLinearScale
private theorem denMonotone (b a d S G H : ℚ) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hd : 0 ≤ d) (hA : a ≤ S) (hD : d ≤ G) (hi : b*S*G ≤ H) :
    b*a*d ≤ H := by
  have hS : 0 ≤ S := ha.trans hA
  calc
    b*a*d ≤ b*S*d := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hb) hd
    _ ≤ b*S*G := mul_le_mul_of_nonneg_left hD (mul_nonneg hb hS)
    _ ≤ H := hi

theorem feedbackElimination64m (n b s h t : ℚ) (hn : 64000000 ≤ n)
    (hb : 0 ≤ b) (hbn : b ≤ n) (hh : 0 ≤ h) (ht : t ≤ 20*n)
    (hs : 9996*n/10000 < s) (hsprod : (999/1000)*n^2 ≤ s*(s-1))
    (hgap : 33000 ≤ s-b)
    (hi : b*(s*(s-1))*(s-b) ≤ h^3)
    (h7 : h ≤ 7*t/6 + 7*b/2)
    (h100 : h ≤ 100*t/99 + 50*b)
    (hfiber : 2*s ≤ b^2) : False := by
  have hn0 : 0 < n := by linarith
  have hn2 : 0 < n^2 := by positivity
  have hn3 : 0 < n^3 := by positivity
  have h27 : h ≤ 27*n := by linarith
  have hp27 : h^3 ≤ (27*n)^3 := by gcongr
  have hz1 := denMonotone b ((999/1000)*n^2) 33000 (s*(s-1)) (s-b)
    ((27*n)^3) hb (by positivity) (by norm_num) hsprod hgap (hi.trans hp27)
  have hz1' : ((999/1000)*33000*b)*n^2 ≤ (27^3*n)*n^2 := by nlinarith only [hz1]
  have hb1raw := (mul_le_mul_iff_left₀ hn2).mp hz1'
  have hb1 : b < 3*n/5 := by linarith
  have hgap2 : (3996/10000)*n ≤ s-b := by linarith
  have hz2 := denMonotone b ((999/1000)*n^2) ((3996/10000)*n) (s*(s-1)) (s-b)
    ((27*n)^3) hb (by positivity) (by positivity) hsprod hgap2 (hi.trans hp27)
  have hz2' : ((999/1000)*(3996/10000)*b)*n^3 ≤ 27^3*n^3 := by nlinarith only [hz2]
  have hb2raw := (mul_le_mul_iff_left₀ hn3).mp hz2'
  have hb2 : b < 50000 := by linarith
  have h2025 : h ≤ (2025/100)*n := by linarith
  have hp2025 : h^3 ≤ ((2025/100)*n)^3 := by gcongr
  have hgap3 : (9988/10000)*n ≤ s-b := by linarith
  have hz3 := denMonotone b ((999/1000)*n^2) ((9988/10000)*n) (s*(s-1)) (s-b)
    (((2025/100)*n)^3) hb (by positivity) (by positivity) hsprod hgap3 (hi.trans hp2025)
  have hz3' : ((999/1000)*(9988/10000)*b)*n^3 ≤ (2025/100)^3*n^3 := by nlinarith only [hz3]
  have hb3raw := (mul_le_mul_iff_left₀ hn3).mp hz3'
  have hb3 : b < 8400 := by linarith
  have hs2 := mul_nonneg (show 0 ≤ 8400-b by linarith) (show 0 ≤ 8400+b by linarith)
  nlinarith only [hs2, hfiber, hn, hs]

end FranklLineAtLinearScale
#print axioms FranklLineAtLinearScale.feedbackElimination64m
