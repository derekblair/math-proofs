import HasseDispatchTime
import HasseDecode

/-! A common parameter multiplier for the two named machines. Keep
the machine outside the time assertion and compare its output with
the executable evaluator on the original Boolean input. -/
namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

theorem factor_difference (k : ℕ) :
    adaptiveFactor k = pairedFactor k + ((2*k)^(2*k)+1)*(2^31*11) := by
  unfold adaptiveFactor pairedFactor Ctrl.ordFactor adaptiveRoundFactor
  ring

/-- Fix either controller before quantifying over inputs and cover
bounds. Every work alphabet is binary. The same multiplier works for
both controllers, even when the cheaper branch is never taken. -/
theorem commonTime (M : Turing.TM2ComputableAux Bool Bool)
    (which : M = pairedMachine ∨ M = adaptiveMachine) :
    (∀ i, Nonempty (M.tm.Γ i ≃ Bool)) ∧ Nat.Primrec (fun k => adaptiveFactor k * 2) ∧
    ∀ (I : Input) (k : ℕ), hasCoverAtMost I k →
      Nonempty (Turing.TM2OutputsInTime M.tm ((encodeInput I).map M.inputAlphabet.symm)
        (some ((Exec.countBits (encodeInput I)).map M.outputAlphabet.symm))
        (adaptiveFactor k * 2 * ((encodeInput I).length+1)^4)) := by
  refine ⟨?_,HasseCounting.times adaptiveFactor_prim (Nat.Primrec.const 2),?_⟩
  · rcases which with rfl | rfl <;> exact fun _ => ⟨Equiv.refl Bool⟩
  intro I k hk
  rw [Exec.countBits_exact]
  rcases which with rfl | rfl
  · have input : (encodeInput I).map pairedMachine.inputAlphabet.symm = encodeInput I := List.map_id _
    have output : (encodeCount (HasseVertexCoverFPT.count I)).map pairedMachine.outputAlphabet.symm =
        encodeCount (HasseVertexCoverFPT.count I) := List.map_id _
    rw [input,output]
    obtain ⟨_,tr,bound⟩ := pairedTrace_bounds I
    have le : pairedFactor k ≤ adaptiveFactor k := by
      rw [factor_difference]
      exact Nat.le_add_right _ _
    exact Trace.outputs (e := controllerEntry pairedInterpolation) (p := pairedBody.body)
      tr ((bound k hk).2.2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 2 le)))
  · have input : (encodeInput I).map adaptiveMachine.inputAlphabet.symm = encodeInput I := List.map_id _
    have output : (encodeCount (HasseVertexCoverFPT.count I)).map adaptiveMachine.outputAlphabet.symm =
        encodeCount (HasseVertexCoverFPT.count I) := List.map_id _
    rw [input,output]
    obtain ⟨_,tr,bound⟩ := adaptiveTrace I
    exact Trace.outputs (e := controllerEntry adaptiveInterpolation) (p := adaptiveBody.body)
      tr (bound.trans (adaptiveBudget_bits I hk).2)

theorem commonCountingFPT (M : Turing.TM2ComputableAux Bool Bool)
    (which : M = pairedMachine ∨ M = adaptiveMachine) : HasseCoverCountingFPT := by
  obtain ⟨_,prim,compute⟩ := commonTime M which
  refine ⟨M,fun k => adaptiveFactor k * 2,4,prim,?_⟩
  intro I k hk
  rw [← Exec.countBits_exact I]
  exact compute I k hk

end HasseCounting.Stack.SampleSweep
