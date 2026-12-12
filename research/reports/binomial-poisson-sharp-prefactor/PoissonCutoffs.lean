import Mathlib
namespace BinomialPoisson
open Real
private theorem sqrtPiLe : √π ≤ (1773/1000 : ℝ) :=
  (sqrt_le_left (by norm_num)).2 (by linarith [pi_lt_d4])

theorem one_cutoff {a C : ℝ} (ha : 0<a) (h : a ≤ 1/78) (hC : C ≤ 5725/10000) :
    2+√π+C/√a ≤ 1/√a := by
  have hpos : 0 < √a := sqrt_pos.2 ha
  have hm : (2+√π)*√a ≤ (3773/1000 : ℝ)*√a :=
    mul_le_mul_of_nonneg_right (by linarith [sqrtPiLe]) hpos.le
  have hb : (3773/1000 : ℝ)*√a ≤ 4275/10000 := by
    have hh : √a ≤ (4275/10000 : ℝ)/(3773/1000) :=
      (sqrt_le_left (by norm_num)).2 (h.trans (by norm_num))
    have hh' := (le_div_iff₀ (by norm_num : (0:ℝ)<3773/1000)).1 hh
    simpa [mul_comm] using hh'
  apply (le_div_iff₀ hpos).2
  calc
    (2+√π+C/√a)*√a = (2+√π)*√a+C := by ring_nf; field_simp [hpos.ne']
    _ ≤ 1 := by linarith

theorem two_cutoff {a C : ℝ} (ha : 0<a) (h : a ≤ 1/32) (hC : C ≤ 5725/10000) :
    2+√π+2*C/√a ≤ 2/√a-1 := by
  have hpos : 0 < √a := sqrt_pos.2 ha
  have hm : (3+√π)*√a ≤ (4773/1000 : ℝ)*√a :=
    mul_le_mul_of_nonneg_right (by linarith [sqrtPiLe]) hpos.le
  have hb : (4773/1000 : ℝ)*√a ≤ 8550/10000 := by
    have hh : √a ≤ (8550/10000 : ℝ)/(4773/1000) :=
      (sqrt_le_left (by norm_num)).2 (h.trans (by norm_num))
    have hh' := (le_div_iff₀ (by norm_num : (0:ℝ)<4773/1000)).1 hh
    simpa [mul_comm] using hh'
  have hmain : 3+√π+2*C/√a ≤ 2/√a := by
    apply (le_div_iff₀ hpos).2
    calc
      (3+√π+2*C/√a)*√a = (3+√π)*√a+2*C := by ring_nf; field_simp [hpos.ne']
      _ ≤ 2 := by linarith
  linarith
#print axioms one_cutoff
#print axioms two_cutoff
end BinomialPoisson
