import JumpStarTests

/-! # A costed truth-table reduction with no counting premise -/

namespace JumpStar.Matrix
open HasseTreedepth Param
open HasseJump.AnchorOrder (divFour divFour_size divFour_fpt fours countFour)

theorem tests_size (M : CostModel) :
    PolyIn (fun x : clique.I => csize (tests x)) clique.size :=
  PolyIn.comp (f := id) (pts_tests (M := M)).2 polyIn_csize_clique

/-- All queries are prepared before the first answer is seen. The target
sees a unary prime, a height-two order, its deletion list and the optimum.
The same combiner as for divisibility of extension counts suffices. -/
noncomputable def primeReduction (M : CostModel) : TTReduction M clique divFour where
  queries := tests
  combine := combineAnyFalse
  correct := tests_correct
  computable := FPTComputable.of_pt (pts_tests (M := M)).1 polyIn_csize_clique
  combine_runs := combineAnyFalse_runs M
  paramBound k := 2*(k^2+1)
  param_le := tests_param
  size_le := by
    obtain ⟨c,e,bound⟩ := tests_size M
    exact ⟨fun _ => c,e,fun x q hq =>
      (divFour_size q).trans ((csize_le_of_mem hq).trans (bound x))⟩
  length_le := by
    refine ⟨fun k => k+1,0,fun x => ?_⟩
    rw [pow_zero,mul_one]
    exact tests_short x

theorem w1_of_divisibility {M : CostModel} (h : FPT M divFour) :
    ∀ P, W1 M P → FPT M P := by
  intro P hP
  obtain ⟨R⟩ := w1Hard_clique M P hP
  exact R.fpt ((primeReduction M).fpt h)

/-- A second route from an exact counter to the decision consequence.
The algorithm need never assemble the clique count. -/
theorem w1_via_bits {M : CostModel} (h : FPTComputable M fours countFour) :
    ∀ P, W1 M P → FPT M P :=
  w1_of_divisibility (divFour_fpt h)

#check primeReduction
#check w1_of_divisibility
#print axioms tests_size
#print axioms primeReduction
#print axioms w1_of_divisibility
#print axioms w1_via_bits

end JumpStar.Matrix
