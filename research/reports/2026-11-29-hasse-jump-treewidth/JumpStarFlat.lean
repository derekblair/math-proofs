import JumpStarTape
import MathProofs.HasseJump.CountingReplace

/-! # A single list of digit questions for each counting problem -/

namespace JumpStar.Matrix
open HasseTreedepth Param
open HasseJump.WeightedCNF (Problem SharpW1 JumpReduction WordTable)
open HasseJump.CountingPosition.Flat renaming target → digitProblem
open HasseJump.CountingEncode (word)

/-- The same generated list serves the total caller, the run with a
decider and substitution of any code-bounded decision truth table. -/
theorem sharp_flat (M : CostModel) (P : Problem) (hP : SharpW1 M P) :
    ∃ r : JumpReduction M P, WordTable M P digitProblem r.positions ∧
      (∀ x, (r.positions x).length ≤ csize (r.ask x)) ∧
      (∀ x, csize (r.positions x) ≤ csize (r.ask x) * (2*csize (r.ask x)+5)) ∧
      (∀ (U : ParamProblem) (R : TTReduction M digitProblem U),
        WordTable M P U (fun x => ((r.positions x).map R.queries).flatten) ↔
          FPTBound P.base (fun x => csize (((r.positions x).map R.queries).flatten))) ∧
      (FPT M digitProblem →
        ∃ t, M.Runs (fun x => ((r.positions x).map digitProblem.answer,word (P.value x))) t ∧
          FPTBound P.base (fun x => t x + csize (r.positions x) +
            csize ((r.positions x).map digitProblem.answer) + csize (word (P.value x)))) := by
  obtain ⟨r,cost,_⟩ := sharp_tape M P hP
  have flat := r.flat_table cost
  exact ⟨r,flat,r.positions_length,r.positions_size,fun _ R => flat.substitute_iff R,flat.run⟩

#check sharp_flat
#print axioms sharp_flat

end JumpStar.Matrix
