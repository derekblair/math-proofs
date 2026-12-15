import Mathproofs.Combinatorics.TernaryFourBallRows20
import Mathproofs.Combinatorics.TernaryFourBallRows23
import Mathproofs.Combinatorics.TernaryTokushigeProblem

/-!
# Ternary Hamming burning numbers in dimensions 20 and 23

`b(H(20,3)) = 15` and `b(H(23,3)) = 17`. These are two of the six burning numbers in
`TokushigeProblem.SixBurningNumbers`.

* Upper bounds: Tokushige's constant-word covers (`TokushigeProblem.upper_cover`).
* Lower bounds: the four-ball criterion `FourBall.no_cover_of_rows` with kernel-checked
  certificates (`FourBall.Rows20.no_cover_14`, `FourBall.Rows23.no_cover_16`).

The four-ball criterion does not settle `n = 15, 18, 21, 24`. In each of these dimensions
some profile leaves no more words outside the first four balls than the remaining balls
can hold. `sixBurningNumbers_iff` reduces `SixBurningNumbers` to exactly those four lower
bounds.
-/

namespace TokushigeProblem
open TernaryCover

/-- Tokushige's upper bound and a matching non-existence result give the burning
number. -/
theorem burningNumberIs_of_no_cover (n L : Nat) (hn : 2 ≤ n) (hL : (2*n)/3 + 2 = L + 1)
    (h : ¬ HasHammingBurningCover n L) : BurningNumberIs n (L + 1) := by
  refine ⟨?_, fun l hl hcov => h (hammingBurning_mono n l L (by omega) hcov)⟩
  rw [← hL]
  exact upper_cover n hn

/-- `b(H(20,3)) = 15`. -/
theorem burningNumber_20 : BurningNumberIs 20 15 :=
  burningNumberIs_of_no_cover 20 14 (by decide) (by decide) FourBall.Rows20.no_cover_14

/-- `b(H(23,3)) = 17`. -/
theorem burningNumber_23 : BurningNumberIs 23 17 :=
  burningNumberIs_of_no_cover 23 16 (by decide) (by decide) FourBall.Rows23.no_cover_16

/-- The four lower bounds that `SixBurningNumbers` still needs. They are stated here, not
proved. -/
def RemainingFourLowerBounds : Prop :=
  ¬ HasHammingBurningCover 15 11 ∧ ¬ HasHammingBurningCover 18 13 ∧
    ¬ HasHammingBurningCover 21 15 ∧ ¬ HasHammingBurningCover 24 17

/-- **The exact remaining gap.** Dimensions 20 and 23 are settled, so the six burning
numbers claimed by PR #296 are equivalent to four non-existence statements. -/
theorem sixBurningNumbers_iff : SixBurningNumbers ↔ RemainingFourLowerBounds := by
  constructor
  · rintro ⟨h15, h18, -, h21, -, h24⟩
    exact ⟨h15.2 11 (by decide), h18.2 13 (by decide), h21.2 15 (by decide),
      h24.2 17 (by decide)⟩
  · rintro ⟨h15, h18, h21, h24⟩
    exact ⟨burningNumberIs_of_no_cover 15 11 (by decide) (by decide) h15,
      burningNumberIs_of_no_cover 18 13 (by decide) (by decide) h18, burningNumber_20,
      burningNumberIs_of_no_cover 21 15 (by decide) (by decide) h21, burningNumber_23,
      burningNumberIs_of_no_cover 24 17 (by decide) (by decide) h24⟩

end TokushigeProblem

#print axioms TokushigeProblem.burningNumber_20
#print axioms TokushigeProblem.burningNumber_23
#print axioms TokushigeProblem.sixBurningNumbers_iff
