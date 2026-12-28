import JumpStarCounting
import MathProofs.HasseJump.CountingBitRun

/-! # A truth-table reduction to the decision problem for one digit -/

namespace JumpStar.Matrix
open HasseTreedepth Param
open HasseJump.WeightedCNF (Problem SharpW1 JumpReduction source_width)
open HasseJump.AnchorOrder (fours countFour)
open HasseJump.CountingPosition (reply calls_le questions_le replies_le four_iff)

/-- The one-bit queries need only the original deletion parameter.
Their number can depend on the input size. The tag is retained by the
caller, who recovers canonical source digits from the padded rows. -/
theorem sharp_position (M : CostModel) (P : Problem) (hP : SharpW1 M P) :
    ∃ r : JumpReduction M P, r.PositionCost ∧
      (∀ x, ((r.bitRows x).map fun z => z.2.length).sum ≤ csize (r.ask x)) ∧
      (∀ x, csize (r.bitRows x) ≤ csize (r.ask x) * (2*csize (r.ask x) + 5)) ∧
      (∀ x, csize ((r.bitRows x).map reply) ≤ 4 * csize (r.ask x)) ∧
      (FPT M (HasseJump.CountingPosition.problem fours countFour) →
        r.PositionRun ∧ FPT M (HasseJump.CountingPosition.problem P.base P.value)) := by
  obtain ⟨r⟩ := sharp_hard M P hP
  have cost := r.position_cost (source_width hP)
  refine ⟨r,cost,fun x => calls_le (r.ask x),fun x => questions_le (r.ask x),
    fun x => replies_le (r.ask x),fun h => ⟨r.position_run cost h,?_⟩⟩
  exact (HasseJump.CountingPosition.source_iff hP).mpr (r.fpt (four_iff.mp h))

#check sharp_position
#print axioms sharp_position

end JumpStar.Matrix
