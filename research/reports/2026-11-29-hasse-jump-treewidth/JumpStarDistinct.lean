import JumpStarCalls
import MathProofs.HasseJump.CountingPairPromise

/-! # A nonadaptive reduction with no repeated numbered order digit

The running time and the written charge include the position plan
and restoration for an arbitrary Boolean list. Only the last execution
claim requires a decider for the target.
-/

namespace JumpStar.Matrix
open HasseTreedepth Param
open HasseJump.WeightedCNF (Problem SharpW1 JumpReduction WordTable CallTable)
open HasseJump.CountingPosition.Flat renaming target → digitProblem
open HasseJump.CountingPosition.Paired (bank batch span matrices bank_mem bank_nodup
  batch_length batch_size certified erase_certified restricted restricted_iff)
open HasseJump.CountingEncode (word)

theorem sharp_distinct (M : CostModel) (P : Problem) (hP : SharpW1 M P) :
    ∃ r : JumpReduction M P, WordTable M P digitProblem (fun x => batch (r.ask x)) ∧
      (∀ x, ((batch (r.ask x)).map HasseJump.CountingPosition.Paired.key).Nodup) ∧
      (∀ x, (matrices (r.ask x)).card ≤ r.bound (P.base.param x)) ∧
      (∀ x, (batch (r.ask x)).length =
        ∑ d ∈ matrices (r.ask x), span (d.1 / 2)) ∧
      (∀ x, csize (batch (r.ask x)) ≤
        (∑ d ∈ matrices (r.ask x), span (d.1 / 2) * (16 * (d.1+1)^2)) + 1) ∧
      (∀ x, ∀ q ∈ batch (r.ask x), digitProblem.param q ≤ 2*((r.bound (P.base.param x))^2+1)) ∧
      (FPT M digitProblem →
        ∃ t, M.Runs (fun x => ((batch (r.ask x)).map digitProblem.answer,word (P.value x))) t ∧
          FPTBound P.base (fun x => t x + csize (batch (r.ask x)) +
            csize ((batch (r.ask x)).map digitProblem.answer) + csize (word (P.value x)))) := by
  obtain ⟨r,table,_⟩ := sharp_flat M P hP
  have distinct : WordTable M P digitProblem (fun x => batch (r.ask x)) :=
    table.distinct_positions
  refine ⟨r,distinct,fun x => bank_nodup (r.positions x),?_,
    fun x => batch_length (r.ask x),fun x => batch_size (r.ask x),?_,distinct.run⟩
  · intro x
    unfold matrices
    apply (List.toFinset_card_le _).trans
    rw [List.length_map]
    exact r.calls x
  · intro x q h
    exact r.positions_param x q (bank_mem h).1

theorem sharp_distinct_return (M : CostModel) (P : Problem) (hP : SharpW1 M P) :
    ∃ r : JumpReduction M P, ∀ (U : ParamProblem)
      (R : TTReduction M digitProblem U) (S : TTReduction M U digitProblem),
        WordTable M P digitProblem (fun x =>
          bank (CallTable.expand S (CallTable.expand R (r.positions x)))) := by
  obtain ⟨r,table,_⟩ := sharp_flat M P hP
  exact ⟨r,fun _ R S => ((table.calls.substitute R).substitute S).distinct_positions⟩

/-- The target can itself promise the factorial interval. Its
declared size is only the number of vertices. -/
theorem sharp_restricted (M : CostModel) (P : Problem) (hP : SharpW1 M P) :
    ∃ r : JumpReduction M P, WordTable M P restricted (fun x => certified (r.positions x)) ∧
      (∀ x, (certified (r.positions x)).map Subtype.val = batch (r.ask x)) ∧
      (FPT M restricted → FPTComputable M P.base P.value) := by
  obtain ⟨r,table,_⟩ := sharp_flat M P hP
  exact ⟨r,table.calls.restricted_positions,fun x => erase_certified (r.positions x),
    fun h => sharp_of_four (restricted_iff.mp h) P hP⟩

#check sharp_restricted
#print axioms sharp_restricted
#check sharp_distinct
#print axioms sharp_distinct
#check sharp_distinct_return
#print axioms sharp_distinct_return

end JumpStar.Matrix
