import Mathlib

namespace FranklAt50000

theorem lowerCubic (n b h s z H b₀ c u : ℚ)
    (hn : 50000 ≤ n) (hh : 0 < h) (hH : 0 < H) (hhmax : h ≤ H)
    (hs : 0.979 ≤ s) (hb₀ : 0 < b₀) (hb : b₀ ≤ b)
    (hc : 0 < c) (hc0 : c ≤ 0.979-2*H/(b₀*50000))
    (hu : u < c^3*50000/H^2)
    (hinc : (s-2*h/(b*n))^3*n/h^2 ≤ z) : u < z := by
  have hn0 : 0 < n := by linarith
  have hb0 : 0 < b := lt_of_lt_of_le hb₀ hb
  have hnSq : 0 < h^2 := by positivity
  have hp : 0 < b*n := by positivity
  have hnProd : b₀*50000 ≤ b*n := mul_le_mul hb hn (by norm_num) hb0.le
  have hfrac : 2*h/(b*n) ≤ 2*H/(b₀*50000) := by
    apply (div_le_div_iff₀ hp (show 0 < b₀*50000 by positivity)).mpr
    calc
      2*h*(b₀*50000) ≤ 2*H*(b₀*50000) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 2*H*(b*n) := mul_le_mul_of_nonneg_left hnProd (by positivity)
  have hgap : c ≤ s-2*h/(b*n) := by linarith
  have hx0 : 0 ≤ s-2*h/(b*n) := by linarith
  have hc3 : c^3 ≤ (s-2*h/(b*n))^3 := by gcongr
  have hnum : c^3*50000 ≤ (s-2*h/(b*n))^3*n :=
    mul_le_mul hc3 hn (by norm_num) (by positivity)
  have hden : h^2 ≤ H^2 := by gcongr
  have hd : c^3*50000/H^2 ≤ (s-2*h/(b*n))^3*n/h^2 := by
    apply (div_le_div_iff₀ (by positivity) hnSq).mpr
    calc
      c^3*50000*h^2 ≤ c^3*50000*H^2 :=
        mul_le_mul_of_nonneg_left hden (by positivity)
      _ ≤ (s-2*h/(b*n))^3*n*H^2 :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
  exact hu.trans_le (hd.trans hinc)

theorem blockContraction (n b h s z t : ℚ)
    (hn : 50000 ≤ n) (hh : 0 < h) (ht : t ≤ 21)
    (hhmax : h ≤ 28) (hs : 0.979 ≤ s)
    (h10 : h ≤ 10*t/9+5*b)
    (hinc : (s-2*h/(b*n))^3*n/h^2 ≤ z)
    (huLarge : 0.90 ≤ b → z ≤ 59)
    (huMedium : 0.4 ≤ b → b < 0.90 → z ≤ 41)
    (huSmall : 0.02 ≤ b → b < 0.4 → z ≤ 48) :
    b < 0.02 := by
  by_contra! hmin
  by_cases hL : 0.90 ≤ b
  · exact (not_lt_of_ge (huLarge hL))
      (lowerCubic n b h s z 28 0.90 0.97775 59 hn hh (by norm_num)
        hhmax hs (by norm_num) hL (by norm_num) (by norm_num) (by norm_num) hinc)
  have hL' : b < 0.90 := lt_of_not_ge hL
  by_cases hm : 0.4 ≤ b
  · exact (not_lt_of_ge (huMedium hm hL'))
      (lowerCubic n b h s z 28 0.4 0.9762 41 hn hh (by norm_num)
        hhmax hs (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) hinc)
  have hm' : b < 0.4 := lt_of_not_ge hm
  have h34 : h ≤ 25.34 := by linarith
  exact (not_lt_of_ge (huSmall hmin hm'))
    (lowerCubic n b h s z 25.34 0.02 0.928 48 hn hh (by norm_num)
      h34 hs (by norm_num) hmin (by norm_num) (by norm_num) (by norm_num) hinc)

theorem sharperFinal (n b h s v t : ℚ)
    (hn : 50000 ≤ n) (hb : b < 0.02) (hh : 0 ≤ h)
    (hs : 0.979 ≤ s) (hv : 13.8 ≤ v) (ht : t ≤ 21)
    (h45 : h ≤ 45*t/44+45*b/2)
    (hsharp : s^3*(s-b)*n*(1-1/v)*(1-2/v) ≤ h^3) : False := by
  have hlt : h ≤ 22 := by linarith
  have hcu : h^3 ≤ (22:ℚ)^3 := by gcongr
  have hv0 : 0 < v := by linarith
  have hv1 : 1/v ≤ 1/(13.8:ℚ) := by
    apply (div_le_div_iff₀ hv0 (by norm_num)).mpr
    linarith
  have hv2 : 2/v ≤ 2/(13.8:ℚ) := by
    apply (div_le_div_iff₀ hv0 (by norm_num)).mpr
    linarith
  have hsb : (0.959:ℚ) ≤ s-b := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hv11 : 0 ≤ 1-1/v := by linarith
  have hv22 : 0 ≤ 1-2/v := by linarith
  have hcon : (0.979:ℚ)^3*0.959*50000*(1-1/13.8)*(1-2/13.8) ≤
      s^3*(s-b)*n*(1-1/v)*(1-2/v) := by gcongr
  have hnum : (22:ℚ)^3 < (0.979:ℚ)^3*0.959*50000*(1-1/13.8)*(1-2/13.8) := by norm_num
  exact (not_lt_of_ge (hcon.trans (hsharp.trans hcu))) hnum

theorem exactBoundary :
    (0.91:ℚ)*21-18 > 1 ∧
    (0.79:ℚ)*21-14 > 1 ∧
    (8:ℚ)/(0.275*0.0685*0.02) < 22000 ∧
    (4:ℚ)/(0.3935*0.097) < 105 ∧
    (2:ℚ)*(131/31)*(189/92)*2.001*100 < 3480 ∧
    (3480:ℚ)/50000+2*0.008 < 0.087 ∧
    (3480:ℚ)/50000+0.008 < 0.079 ∧
    (314:ℚ)/(0.033*0.4565*50000) < 0.418 ∧
    (0.826:ℚ)-9522/50000 > 0.63 ∧
    (0.7:ℚ)^4*50000/8 > 11^3 ∧
    (4.71:ℚ)^2 > 22.1 ∧
    (223.6:ℚ)^2 < 50000 ∧
    (0.021:ℚ)*4.71*223.6 > 22.1 ∧
    (0.979:ℚ)-(28-0.979)/34 > 0.184 ∧
    (160:ℚ)*0.184-12720/50000 > 28 ∧
    (28:ℚ)+12561/50000 < 28.252 ∧
    (5.292:ℚ)^2 > 28 ∧
    (5.292:ℚ)+1/223.6 < 5.3 ∧
    (33:ℚ)+28.252*5.3^3/(0.90^2*0.90*223.6) < 59 ∧
    (28:ℚ)/(0.979-0.90) < 355 ∧
    (33:ℚ)+28.252*355^3/(0.4^3*50000^2) < 41 ∧
    (28:ℚ)/(0.979-0.4) < 49 ∧
    (2:ℚ)*0.979*50000 > 312^2 ∧
    (312:ℚ)*0.979/22 > 13.8 ∧
    (4.71:ℚ)/223.6 < 0.02107 ∧
    (1:ℚ)-0.02107/(0.096-0.02107) > 0.70 ∧
    (0.7502:ℚ)*50000+1 < 0.3752*(2*50000-1) ∧
    (2:ℚ)-0.3752 < 2.601*(1-0.3752) ∧
    (0.096:ℚ)*2.601 < 0.2498 ∧
    (0.2498:ℚ)*2.001 < 1/2 := by
  norm_num

#print axioms lowerCubic
#print axioms blockContraction
#print axioms sharperFinal
#print axioms exactBoundary

end FranklAt50000
