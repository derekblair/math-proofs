import Mathproofs.Combinatorics.TernaryProductRows21
import Mathproofs.Combinatorics.TernaryProductRows24
import Mathproofs.Combinatorics.TernaryTwoCentreBurning

/-!
# The ternary Hamming burning number in dimension 21, and the gap in dimension 24

`b(H(21,3)) = 16`. With `burningNumber_15`, `burningNumber_18`, `burningNumber_20` and
`burningNumber_23` this is the fifth of the six burning numbers in
`TokushigeProblem.SixBurningNumbers`.

* Upper bound: Tokushige's constant-word covers (`TokushigeProblem.upper_cover`).
* Lower bound: the volume, separate and product tests (`TwoCentre.blocked_of_volume`,
  `TwoCentre.blocked_of_separate`, `ProductHist.blocked_of_product`) with kernel-checked
  certificates (`ProductCheck.H21.no_cover_15`).

`sixBurningNumbers_iff_remaining24` reduces `SixBurningNumbers` to the one lower bound that
is still open in Lean, for `n = 24`. The same tests block 19,023 of the 20,475 profiles of the
first three centres in `H(24,3)` (`ProductCheck.H24.no_cover_17`): 4,681 by volume and 14,342
by product sets. `remainingLowerBound24_iff_remaining` reduces that lower bound to the other
1,452 profiles (`Remaining24`), those for which the pull request's certificate uses a joint
block over several column types.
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

/-- What `RemainingLowerBound24` still needs: the 1,452 profiles of
`ProductCheck.H24.mixed24` block burning sequences of length 17 in `H(24,3)`. -/
def Remaining24 : Prop :=
  ∀ p ∈ ProductCheck.H24.mixed24, TwoCentre.Blocked 24 17 p

/-- **The remaining gap in dimension 24.** The volume and product tests block the other
19,023 profiles, so the lower bound is equivalent to the blocking of the profiles of
`mixed24`. -/
theorem remainingLowerBound24_iff_remaining : RemainingLowerBound24 ↔ Remaining24 :=
  ⟨fun h p _ => TwoCentre.blocked_of_no_cover (by decide) h p, ProductCheck.H24.no_cover_17⟩

/-- The six burning numbers of PR #296 are equivalent to `Remaining24`. -/
theorem sixBurningNumbers_iff_mixed24 : SixBurningNumbers ↔ Remaining24 :=
  sixBurningNumbers_iff_remaining24.trans remainingLowerBound24_iff_remaining

end TokushigeProblem

#print axioms TokushigeProblem.burningNumber_21
#print axioms TokushigeProblem.sixBurningNumbers_iff_remaining24
#print axioms TokushigeProblem.remainingLowerBound24_iff_remaining
#print axioms TokushigeProblem.sixBurningNumbers_iff_mixed24
