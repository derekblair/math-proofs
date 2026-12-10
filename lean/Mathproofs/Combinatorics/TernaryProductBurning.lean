import Mathproofs.Combinatorics.TernaryProductRows21
import Mathproofs.Combinatorics.TernaryTwoCentreBurning

/-!
# The ternary Hamming burning number in dimension 21

`b(H(21,3)) = 16`. With `burningNumber_15`, `burningNumber_18`, `burningNumber_20` and
`burningNumber_23` this is the fifth of the six burning numbers in
`TokushigeProblem.SixBurningNumbers`.

* Upper bound: Tokushige's constant-word covers (`TokushigeProblem.upper_cover`).
* Lower bound: the volume, separate and product tests (`TwoCentre.blocked_of_volume`,
  `TwoCentre.blocked_of_separate`, `ProductHist.blocked_of_product`) with kernel-checked
  certificates (`ProductCheck.H21.no_cover_15`).

`sixBurningNumbers_iff_remaining24` reduces `SixBurningNumbers` to the one lower bound that
is still open in Lean, for `n = 24`.
-/

namespace TokushigeProblem
open TernaryCover

/-- `b(H(21,3)) = 16`. -/
theorem burningNumber_21 : BurningNumberIs 21 16 :=
  burningNumberIs_of_no_cover 21 15 (by decide) (by decide) ProductCheck.H21.no_cover_15

/-- The lower bound that `SixBurningNumbers` still needs. It is stated here, not proved. -/
def RemainingLowerBound24 : Prop :=
  ¬ HasHammingBurningCover 24 17

/-- **The exact remaining gap.** Dimensions 15, 18, 20, 21 and 23 are settled, so the six
burning numbers claimed by PR #296 are equivalent to one non-existence statement. -/
theorem sixBurningNumbers_iff_remaining24 : SixBurningNumbers ↔ RemainingLowerBound24 := by
  rw [sixBurningNumbers_iff_remaining]
  exact ⟨fun h => h.2, fun h => ⟨ProductCheck.H21.no_cover_15, h⟩⟩

end TokushigeProblem

#print axioms TokushigeProblem.burningNumber_21
#print axioms TokushigeProblem.sixBurningNumbers_iff_remaining24
