import JumpStarMail
import MathProofs.HasseJump.CountingTapeSolve

/-! # Nonadaptive counting with a total Boolean combiner -/

namespace JumpStar.Matrix
open HasseTreedepth Param
open HasseJump.WeightedCNF (Problem SharpW1 JumpReduction)
open HasseJump.AnchorOrder (fours countFour)
open HasseJump.CountingPosition (calls_le questions_le fill fill_size)

/-- No promise about the answer values or row lengths enters the caller
time. The number of actual target calls still depends on source size. -/
theorem sharp_tape (M : CostModel) (P : Problem) (hP : SharpW1 M P) :
    ∃ r : JumpReduction M P, r.TapeCost ∧ r.TotalMail ∧
      (∀ x, ((r.bitRows x).map fun z => z.2.length).sum ≤ csize (r.ask x)) ∧
      (∀ x, csize (r.bitRows x) ≤ csize (r.ask x) * (2*csize (r.ask x)+5)) ∧
      (∀ x y, csize (fill (r.ask x) y) ≤ 4*csize (r.ask x)) ∧
      (FPT M (HasseJump.CountingPosition.problem fours countFour) → r.TapeRun) := by
  obtain ⟨r,mail,word,position⟩ := sharp_mail M P hP
  have cost := r.tape_cost word position
  exact ⟨r,cost,mail,fun x => calls_le (r.ask x),
    fun x => questions_le (r.ask x),fun x y => fill_size (r.ask x) y,r.tape_run cost⟩

#check sharp_tape
#print axioms sharp_tape

end JumpStar.Matrix
