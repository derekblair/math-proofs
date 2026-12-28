import JumpStarCounting
import MathProofs.HasseJump.CountingEncodeRun

/-! # Canonical binary output at both ends of the reduction -/

namespace JumpStar.Matrix
open HasseTreedepth Param
open HasseJump.WeightedCNF (Problem SharpW1 JumpReduction source_width)
open HasseJump.AnchorOrder (Batch fours countFour)

/-- For every class member, obtaining the source digits from genuine
binary mail has a charged recovery program. With a natural-leaf or
binary counter one run produces both the mail and the final digits. -/
theorem sharp_word (M : CostModel) (P : Problem) (hP : SharpW1 M P) :
    ∃ r : JumpReduction M P, r.WordCost ∧
      (∀ x, csize ((r.ask x).map Batch.bits) ≤ 2 * csize (r.ask x)) ∧
      (FPTComputable M fours countFour ∨ FPTComputable M fours Batch.binaryAnswer →
        r.WordRun) := by
  obtain ⟨r⟩ := sharp_hard M P hP
  have cost := r.word_cost (source_width hP)
  exact ⟨r,cost,fun x => Batch.mail_size (r.ask x),
    fun h => r.word_run cost (h.elim id (Batch.counter_iff (M := M)).mp)⟩

#check sharp_word
#print axioms sharp_word

end JumpStar.Matrix
