import JumpStarFlat
import MathProofs.HasseJump.CountingDepth
import MathProofs.HasseJump.CountingNormalize

/-! # Decision substitution after the counting reduction

One fixed position list suffices for every further decision reduction.
No extra restriction on the coding of the intermediate instances is
required for the machine running time.
-/

namespace JumpStar.Matrix
open HasseTreedepth Param
open HasseJump.WeightedCNF (Problem SharpW1 JumpReduction WordTable CallTable DepthTable DepthCode)
open HasseJump.CountingPosition.Flat (target clip)
open HasseJump.CountingEncode (word)

theorem sharp_calls (M : CostModel) (P : Problem) (hP : SharpW1 M P) :
    ∃ r : JumpReduction M P, WordTable M P target r.positions ∧
      ∀ (U : ParamProblem) (R : TTReduction M target U),
        let qs := fun x => CallTable.expand R (r.positions x)
        CallTable M P U qs ∧
        (FPT M U →
          ∃ t, M.Runs (fun x => (qs x,(qs x).map U.answer,word (P.value x))) t ∧
            FPTBound P.base (fun x => t x + (qs x).length +
              csize ((qs x).map U.answer) + csize (word (P.value x)))) := by
  obtain ⟨r,table,_⟩ := sharp_flat M P hP
  refine ⟨r,table,fun _ R => ?_⟩
  have calls := table.calls.substitute R
  exact ⟨calls,calls.run⟩

/-- The intermediate target can even use codes of exponential unary
size. The depth condition is imposed only at the last target. -/
theorem sharp_depth (P : Problem) (hP : SharpW1 treeModel P) :
    ∃ r : JumpReduction treeModel P, WordTable treeModel P target r.positions ∧
      ∀ (U V : ParamProblem) (R : TTReduction treeModel target U)
        (S : TTReduction treeModel U V),
        let qs := fun x => CallTable.expand R (r.positions x)
        DepthTable P U qs ∧
          (DepthCode V.I → WordTable treeModel P V (fun x => CallTable.expand S (qs x))) := by
  obtain ⟨r,table,_⟩ := sharp_flat treeModel P hP
  refine ⟨r,table,fun _ _ R S => ?_⟩
  have inner := table.depths.substitute R
  exact ⟨inner,fun h => (inner.substitute S).written h⟩

/-- Return to the original position target via any intermediate
problem. Keep every occurrence and clip only the excess indices. -/
theorem sharp_normalized (M : CostModel) (P : Problem) (hP : SharpW1 M P) :
    ∃ r : JumpReduction M P, WordTable M P target r.positions ∧
      ∀ (U : ParamProblem) (R : TTReduction M target U) (S : TTReduction M U target),
        WordTable M P target (fun x =>
          (CallTable.expand S (CallTable.expand R (r.positions x))).map clip) := by
  obtain ⟨r,table,_⟩ := sharp_flat M P hP
  exact ⟨r,table,fun _ R S => ((table.calls.substitute R).substitute S).normalize⟩

#check sharp_normalized
#print axioms sharp_normalized
#check sharp_calls
#print axioms sharp_calls
#check sharp_depth
#print axioms sharp_depth

end JumpStar.Matrix
