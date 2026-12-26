import MathProofs.ATSPCore.Enumeration

/-! Certificates for the five factor and overlay rates before
subexponential overhead. The parameters are exact rational numbers. -/
namespace ATSPCore
variable {p m d s : ℕ}

theorem plain90 (hp : 1*p ≥ 9*m) (hh : d+s ≤ m) :
    branch p m d s ≤ (1959/1000)^(m+p) := by
  have ht := last_tilt (p := p) (m := m) (r := 1) (by omega)
    (by norm_num : (0:ℚ) < 1/8) (by norm_num : (0:ℚ) ≤ 36)
  rw [one_mul] at ht
  refine ((plain (by omega) hh).trans ht).trans ?_
  apply proportion (M := 1) (P := 9) (by decide) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num

theorem plain75 (hp : 1*p ≥ 3*m) (hh : d+s ≤ m) :
    branch p m d s ≤ (79/20)^(m+p) := by
  have ht := last_tilt (p := p) (m := m) (r := 1) (by omega)
    (by norm_num : (0:ℚ) < 1/2) (by norm_num : (0:ℚ) ≤ 36)
  rw [one_mul] at ht
  refine ((plain (by omega) hh).trans ht).trans ?_
  apply proportion (M := 1) (P := 3) (by decide) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num

set_option exponentiation.threshold 1100 in
set_option maxHeartbeats 800000 in
theorem plain747 (hp : 253*p ≥ 747*m) (hh : d+s ≤ m) :
    branch p m d s ≤ (799/200)^(m+p) := by
  have ht := last_tilt (p := p) (m := m) (r := 1) (by omega)
    (by norm_num : (0:ℚ) < 253/494) (by norm_num : (0:ℚ) ≤ 36)
  rw [one_mul] at ht
  refine ((plain (by omega) hh).trans ht).trans ?_
  apply proportion (M := 253) (P := 747) (by decide) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num

theorem overlay85 (hp : 3*p ≥ 17*m) (hh : d+s ≤ 2*m) (hm : d ≤ m) :
    branch p m d s ≤ (96/25)^(m+p) := by
  have ht := last_tilt (p := p) (m := m) (r := 2) (by omega)
    (by norm_num : (0:ℚ) < 6/11) (by norm_num : (0:ℚ) ≤ (14872/75))
  refine ((depth_one (by omega) hh hm).trans ht).trans ?_
  apply proportion (M := 3) (P := 17) (by decide) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num

theorem overlay94 (hp : 3*p ≥ 47*m) (hh : d+s ≤ 2*m) (hm : d ≤ m) :
    branch p m d s ≤ (1967/1000)^(m+p) := by
  have ht := last_tilt (p := p) (m := m) (r := 2) (by omega)
    (by norm_num : (0:ℚ) < 6/41) (by norm_num : (0:ℚ) ≤ (14872/75))
  refine ((depth_one (by omega) hh hm).trans ht).trans ?_
  apply proportion (M := 3) (P := 47) (by decide) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num

end ATSPCore
