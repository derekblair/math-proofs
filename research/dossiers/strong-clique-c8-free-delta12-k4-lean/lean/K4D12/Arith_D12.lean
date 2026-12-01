module

public import KGLow.Staircase_Arith
public import Mathlib.Tactic.IntervalCases

/-!
  `K4D12.Arith_D12`: Wall-2 arithmetic at `k = 4, Δ = 12, δ = 0` (`checks/wall2_arith_d12.py`):
  Case 1 (`b = 0`) margins, Case 2a (`m ≤ 2`) and Case 2b (`m ≥ 3`) lower bounds, with the
  single Case-2b equality `(d, b, j) = (0, 2, 1)` (W2-b) isolated. Finite case checks over
  concrete integers. Native, Neon review pending.
-/

namespace K4D12

open KGLow

@[expose] public section

theorem baseZ_d12_0 : baseZ 4 12 0 0 = 2 := by unfold baseZ; decide
theorem baseZ_d12_1 : baseZ 4 12 0 1 = 8 := by unfold baseZ; decide
theorem baseZ_d12_2 : baseZ 4 12 0 2 = 8 := by unfold baseZ; decide

theorem lowerZ_w2b : lowerZ 4 12 0 0 2 1 = 8 := by
  unfold lowerZ betaStarZ betaIZ betaIIZ baseZ; decide

/-- **Case 2a (`m ≤ 2`) at `Δ = 12`.** -/
theorem arith2a_d12 (d b j : ℕ) (hd : d ≤ 2) (hb1 : 1 ≤ b) (hdb : d + b ≤ 7)
    (hm2 : 7 - d - b ≤ 2) (hj : j ≤ 7 - d - b) :
    3 ≤ lowerZ 4 12 0 (d : ℤ) (b : ℤ) (j : ℤ) := by
  have hb : b ≤ 7 := by omega
  have hj2 : j ≤ 2 := by omega
  interval_cases d <;> interval_cases b <;> interval_cases j <;>
    first | omega | (unfold lowerZ betaStarZ betaIZ betaIIZ baseZ; decide)

/-- **Case 2b (`m ≥ 3`) at `Δ = 12`**, strict except at W2-b `(d, b, j) = (0, 2, 1)`. -/
theorem arith2b_d12 (d b j : ℕ) (hd : d ≤ 2) (hb1 : 1 ≤ b) (hm3 : 3 ≤ 7 - d - b)
    (hj : j ≤ 7 - d - b) (hne : ¬ (d = 0 ∧ b = 2 ∧ j = 1)) :
    ((d : ℤ) + (b : ℤ)) * (6 - (d : ℤ) - (b : ℤ)) < lowerZ 4 12 0 (d : ℤ) (b : ℤ) (j : ℤ) := by
  have hb : b ≤ 4 := by omega
  have hj6 : j ≤ 6 := by omega
  interval_cases d <;> interval_cases b <;> interval_cases j <;>
    first | omega | (unfold lowerZ betaStarZ betaIZ betaIIZ baseZ; decide)

end
end K4D12
