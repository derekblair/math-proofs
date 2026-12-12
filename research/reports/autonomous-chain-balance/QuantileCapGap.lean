import Mathlib
namespace QuantileCapGap

theorem pointwise_gap (a b : ℚ) :
    min a b * (a-min a b)=b*(a-min a b) ∧
    (a*min a b-(min a b)^2/2)-(b*min a b-(min a b)^2/2) =
      b*(a-min a b)-min a b*(b-min a b) := by
  by_cases h : a≤b
  · rw [min_eq_left h]
    constructor <;> ring
  · have hb : b≤a := le_of_not_ge h
    rw [min_eq_right hb]
    constructor <;> ring

theorem covariance_certificate (A B F M D U V T cov : ℚ)
    (hA : (F*M+U)/2≤A) (hskew : B-A=F*D+cov-U)
    (hcov : cov^2≤V*T)
    (hpos : 0<F*M+3*U-2*F*D)
    (hstrict : 4*V*T<(F*M+3*U-2*F*D)^2) : B<2*A := by
  by_contra hn
  have h : F*M+3*U-2*F*D≤2*cov := by linarith
  have h2 : (F*M+3*U-2*F*D)^2≤(2*cov)^2 := by
    exact (sq_le_sq₀ (by linarith) (by linarith)).mpr h
  nlinarith

def p (z : ℚ) := (1-z)^2/2+(1-z)^3/6+(1-z)^4/12
def rhs (z : ℚ) := z/2+3*z*p z/2

theorem entropy_lower_at747 : (7:ℚ)/200 < p (747/1000) := by norm_num [p]
theorem exp_series_upper_log :
    (115:ℚ)/32 < 1+(32:ℚ)/25+(32/25:ℚ)^2/2+(32/25:ℚ)^3/6+
      (32/25:ℚ)^4/24+(32/25:ℚ)^5/120+(32/25:ℚ)^6/720 := by norm_num
theorem sqrt_035_bound : (7:ℚ)/200 < (1871/10000:ℚ)^2 := by norm_num

theorem polynomial_rhs_monotone (z : ℚ) (hz : 747/1000≤z) (h1 : z≤1) :
    rhs (747/1000)≤rhs z := by
  let e : ℚ := 1-z
  let c : ℚ := 253/1000
  have he : 0≤e := by dsimp [e]; linarith
  have hec : e≤c := by dsimp [e,c]; linarith
  have hc : 0≤c := by norm_num [c]
  have hh : 0≤c-e := by linarith
  have h2 : c^2-e^2≤(c-e)*(2*c) := by nlinarith [sq_nonneg (c-e)]
  have h3 : c^3-e^3≤(c-e)*(3*c^2) := by
    have hp : 0≤(c-e)^2*(2*c+e) := mul_nonneg (sq_nonneg _) (by positivity)
    nlinarith
  have h4 : c^4-e^4≤(c-e)*(4*c^3) := by
    have hp : 0≤(c-e)^2*(3*c^2+2*c*e+e^2) := mul_nonneg (sq_nonneg _) (by positivity)
    nlinarith
  have hP : c^2/2+c^3/6+c^4/12-(e^2/2+e^3/6+e^4/12) ≤
      (c-e)*(c+c^2/2+c^3/3) := by
    calc
      _ = (c^2-e^2)/2+(c^3-e^3)/6+(c^4-e^4)/12 := by ring
      _ ≤ ((c-e)*(2*c))/2+((c-e)*(3*c^2))/6+((c-e)*(4*c^3))/12 :=
        add_le_add (add_le_add (div_le_div_of_nonneg_right h2 (by norm_num))
          (div_le_div_of_nonneg_right h3 (by norm_num))) (div_le_div_of_nonneg_right h4 (by norm_num))
      _ = _ := by ring
  have hpz : 0≤e^2/2+e^3/6+e^4/12 := by positivity
  have hzpos : 0≤z-747/1000 := by linarith
  have hmult : 0≤(z-747/1000)*(e^2/2+e^3/6+e^4/12) := mul_nonneg hzpos hpz
  have hP2 := mul_le_mul_of_nonneg_left hP (by norm_num : (0:ℚ)≤ (3/2)*(747/1000))
  have hcoef : 0≤(1:ℚ)/2-(3/2)*(747/1000)*(c+c^2/2+c^3/3) := by norm_num [c]
  have hfinal := mul_nonneg hzpos hcoef
  have heq : c-e=z-747/1000 := by dsimp [c,e]; ring
  rw [heq] at hP2
  unfold rhs p
  rw [show (1:ℚ)-747/1000=c by norm_num [c], show 1-z=e by rfl]
  nlinarith only [hP2,hmult,hfinal]

theorem final_strict :
    (36/125:ℚ)*(1+(1871/10000)*(1+32/25)) < rhs (747/1000) := by
  norm_num [rhs,p]
theorem final_contradiction (z D s K : ℚ)
    (hz : 747/1000≤z) (hz1 : z≤1)
    (hDmax : D≤36/125)
    (hsmax : s ≤ 1871/10000)
    (hK : 0≤K) (hKmax : K≤(36/125)*(1+32/25))
    (h : rhs z≤D+s*K) : False := by
  have hmono := polynomial_rhs_monotone z hz hz1
  have hprod : s*K≤(1871/10000:ℚ)*((36/125)*(1+32/25)) :=
    mul_le_mul hsmax hKmax hK (by norm_num)
  have hf := final_strict
  linarith

theorem false_plain_covariance :
    (8:ℤ)*315*144 > 495*72*9 := by decide
theorem false_normalized_c_covariance :
    (12:ℤ)*220 > 640*4 := by decide
theorem false_reference_covariance :
    (11:ℤ)*1302*2388 > 12*2277*(3471-2277) := by decide
#print axioms pointwise_gap
#print axioms covariance_certificate
#print axioms polynomial_rhs_monotone
#print axioms final_contradiction

section RealKernel
open Real
theorem exp_secant_mono (x y : ℝ) (hx : 0<x) (hxy : x≤y) :
    (Real.exp x-1)/x ≤ (Real.exp y-1)/y := by
  have hy : 0<y := lt_of_lt_of_le hx hxy
  have ht : x/y≤1 := (div_le_one hy).2 hxy
  have hconv := convexOn_exp.2 (Set.mem_univ y) (Set.mem_univ (0:ℝ))
    (div_nonneg (le_of_lt hx) (le_of_lt hy)) (sub_nonneg.mpr ht)
    (by ring : x/y+(1-x/y)=1)
  have hmul : x/y*y=x := div_mul_cancel₀ _ (ne_of_gt hy)
  simp only [smul_eq_mul,mul_zero,add_zero,hmul,Real.exp_zero,mul_one] at hconv
  have hh : Real.exp x-1≤(x/y)*(Real.exp y-1) := by
    calc
      _ ≤ x/y*Real.exp y+(1-x/y)-1 := by linarith
      _ = _ := by ring
  apply (div_le_div_iff₀ hx hy).2
  have h := mul_le_mul_of_nonneg_right hh (le_of_lt hy)
  calc
    _ ≤ ((x/y)*(Real.exp y-1))*y := h
    _ = _ := by rw [mul_assoc,mul_comm (Real.exp y-1) y,←mul_assoc,hmul]; ring

theorem second_kernel_ratio_mono (s x y : ℝ) (hx : 0<x) (hxy : x≤y) :
    1+(1-s-Real.exp (-s))/x ≤ 1+(1-s-Real.exp (-s))/y := by
  have hs : 0 ≤ s + Real.exp (-s) - 1 := by linarith [Real.add_one_le_exp (-s)]
  have h := div_le_div_of_nonneg_left hs hx hxy
  have h1 : (1-s-Real.exp (-s))/x= -(s+Real.exp (-s)-1)/x := by congr 1; ring
  have h2 : (1-s-Real.exp (-s))/y= -(s+Real.exp (-s)-1)/y := by congr 1; ring
  rw [h1,h2,neg_div,neg_div]
  linarith

theorem log_115_over32 : Real.log (115/32:ℝ)<32/25 := by
  have he := Real.sum_le_exp_of_nonneg (x:=(32/25:ℝ)) (by norm_num) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have hlt : (115/32:ℝ)<Real.exp (32/25) := by linarith
  simpa only [Real.log_exp] using Real.log_lt_log (by norm_num : (0:ℝ)<115/32) hlt

theorem log_product_mono (g d e : ℝ) (hd : 0<d) (hde : d≤e) (heg : e≤g) :
    d*(1+Real.log (g/d)) ≤ e*(1+Real.log (g/e)) := by
  have he : 0<e := lt_of_lt_of_le hd hde
  have hg : 0<g := lt_of_lt_of_le he heg
  have hlog : 0 ≤ Real.log (g/e) := Real.log_nonneg ((one_le_div he).2 heg)
  have hq : 0<e/d := div_pos he hd
  have hl := Real.log_le_sub_one_of_pos hq
  have hmul := mul_le_mul_of_nonneg_left hl (le_of_lt hd)
  have hm : d*(e/d-1)=e-d := by field_simp <;> ring
  rw [hm] at hmul
  have hsplit : Real.log (g/d)=Real.log (g/e)+Real.log (e/d) := by
    rw [Real.log_div (ne_of_gt hg) (ne_of_gt hd),
      Real.log_div (ne_of_gt hg) (ne_of_gt he),Real.log_div (ne_of_gt he) (ne_of_gt hd)]
    ring
  rw [hsplit]
  have hp : 0≤(e-d)*Real.log (g/e) := mul_nonneg (sub_nonneg.mpr hde) hlog
  nlinarith
#print axioms exp_secant_mono
#print axioms second_kernel_ratio_mono
#print axioms log_115_over32
#print axioms log_product_mono
end RealKernel

end QuantileCapGap