module

public import KGLow.Staircase_Arith
public import Mathlib.Tactic.IntervalCases

/-!
  `K4D11.Arith_D11`: Wall-2 arithmetic at `k = 4, Δ = 11, δ = 0`, `d = 1` only (`|U| = 6`;
  `checks/wall2_arith_d11.py`: all `d = 1` sub-cases pass; `d = 0` is cell (7,0) = W70, `d = 2` is
  cell (5,·), both handled separately). Finite case checks over concrete integers.
  Native, Neon review pending.
-/

namespace K4D11

open KGLow

-- keep lint logs (which embed the absolute source path) out of the .olean, so cold replay is byte-identical
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

@[expose] public section

theorem baseZ_d11_1 : baseZ 4 11 0 1 = 6 := by unfold baseZ; decide

/-- **Case 2a (`m ≤ 2`) at `Δ = 11`, `d = 1`.** -/
theorem arith2a_d11 (b j : ℕ) (hb1 : 1 ≤ b) (hb : b ≤ 6)
    (hm2 : 6 - b ≤ 2) (hj : j ≤ 6 - b) :
    3 ≤ lowerZ 4 11 0 (1 : ℤ) (b : ℤ) (j : ℤ) := by
  have hj2 : j ≤ 2 := by omega
  interval_cases b <;> interval_cases j <;>
    first | omega | (unfold lowerZ betaStarZ betaIZ betaIIZ baseZ; decide)

/-- **Case 2b (`m ≥ 3`) at `Δ = 11`, `d = 1`**, strict. -/
theorem arith2b_d11 (b j : ℕ) (hb1 : 1 ≤ b) (hm3 : 3 ≤ 6 - b) (hj : j ≤ 6 - b) :
    ((1 : ℤ) + (b : ℤ)) * (6 - 1 - (b : ℤ)) < lowerZ 4 11 0 (1 : ℤ) (b : ℤ) (j : ℤ) := by
  have hb : b ≤ 3 := by omega
  have hj5 : j ≤ 5 := by omega
  interval_cases b <;> interval_cases j <;>
    first | omega | (unfold lowerZ betaStarZ betaIZ betaIIZ baseZ; decide)

end
end K4D11
