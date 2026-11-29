import Mathlib

namespace BalanceFiveActual

def cnt16 : Fin 10 → ℕ :=
  ![509760, 207360, 141120, 319680, 333504, 228096, 529920, 501120, 1127232, 1294848]

def cnt19 : Fin 10 → ℕ :=
  ![12777004800, 5156524800, 3130041600, 7499116800, 9830419200, 5975020800,
    14769619200, 13553164800, 31689907200, 38029017600]

theorem sixteen_no_balanced (i : Fin 10) :
    3 * cnt16 i < 1605888 ∨ 2 * 1605888 < 3 * cnt16 i := by
  fin_cases i <;> norm_num [cnt16]

theorem nineteen_no_balanced (i : Fin 10) :
    3 * cnt19 i < 46304294400 ∨ 2 * 46304294400 < 3 * cnt19 i := by
  fin_cases i <;> norm_num [cnt19]

theorem sixteen_worst_bias (i : Fin 10) :
    (237 : ℚ)/697 ≤ |(2*(cnt16 i : ℚ)-1605888)/1605888| := by
  fin_cases i <;> norm_num [cnt16, abs_of_nonneg, abs_of_nonpos]

theorem nineteen_worst_bias (i : Fin 10) :
    (2970 : ℚ)/8203 ≤ |(2*(cnt19 i : ℚ)-46304294400)/46304294400| := by
  fin_cases i <;> norm_num [cnt19, abs_of_nonneg, abs_of_nonpos]

#print axioms sixteen_no_balanced
#print axioms nineteen_no_balanced
#print axioms sixteen_worst_bias
#print axioms nineteen_worst_bias
end BalanceFiveActual
