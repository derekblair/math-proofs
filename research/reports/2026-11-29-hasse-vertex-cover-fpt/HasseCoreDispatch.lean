import HasseEmptyOrder
import HassePairedController

/-! Test the core length on the controller before allocating the
grid or pair words. On an empty core only the word of one is needed.
The census, factorials, accumulation and protocol are common to both
paths. The machine has no flag to select a path from outside. -/
namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def adaptiveInterpolation : Flow Bus :=
  .test (Odometer.emptyCode (loop .size))
    (Arith.oneWord (.work .wd) (slot .tmp) (.work .out)) pairedInterpolation

/-- One test plus the one-word builder at output width n²+2. -/
def shortcutCost (n : ℕ) := 3*(n*n+1)+7+1

noncomputable def adaptiveInterpCost (I : Input) :=
  if (Exec.core I).length = 0 then shortcutCost I.n else pairedInterpStage.cost I + 1

theorem adaptiveInterpolation_runs (I : Input) (j : ℕ)
    (hj : j < Loop.rounds I) (hv : Loop.valid I j = true)
    (B : Store Bus) (hb : ∀ x ∈ scratch, B x = []) (ho : B (.work .out) = []) :
    RunsLE adaptiveInterpolation (rest I j B)
      (Function.update (rest I j B) (.work .out)
        (enc (Points.interpWidth I.n) (Cons.interpNat (Points.order I j))))
      (adaptiveInterpCost I) := by
  have test := Layout.emptyCode_unary (A := loop .size) (n := (Exec.core I).length)
    (s := rest I j B) rfl
  by_cases h : (Exec.core I).length = 0
  · rw [decide_eq_true h] at test
    have coeff : Cons.interpNat (Points.order I j) = 1 := emptyCore_coefficient I j hj hv h
    rw [adaptiveInterpCost, if_pos h, coeff, Nat.cast_one]
    have tmp : rest I j B (slot .tmp) = [] :=
      hb (slot .tmp) (by simp [scratch_mem, slot])
    exact RunsLE.yes test ((Arith.oneWord_runs (W := Port.work Private.wd)
      (W' := slot .tmp) (A := .work .out) (by decide) (I.n*I.n+1)
      (s := rest I j B) rfl tmp ho).le le_rfl)
  · rw [decide_eq_false h] at test
    rw [adaptiveInterpCost, if_neg h]
    exact RunsLE.no test (pairedInterpStage.runs I j hj hv B hb ho)

noncomputable def adaptiveStage : Cons.Interp Bus loop (.work .wd) (.work .out) :=
  { pairedInterpStage with
    flow := adaptiveInterpolation
    cost := adaptiveInterpCost
    runs := adaptiveInterpolation_runs }

noncomputable def adaptiveConsumer : Ctrl.Consumer Private loop (.work .acc) :=
  let term := Cons.makeTerm adaptiveStage unit (slot .z) (slot .tmp) (slot .aux) (slot .save)
    (slot .one) (slot .point) (slot .base) (slot .total) (by decide) factorial_scratch
  Cons.makeConsumer loop_inj rfl rfl term (.work .spare) (.work .acc) (slot .tmp) unit
    controller_work controller_disjoint (by decide) accumulator_fresh addition_scratch

def adaptiveBody : Flow Bus := controllerWith adaptiveInterpolation

def adaptiveCode : Program Bus (Label adaptiveBody.Lbl) :=
  framed (controllerEntry adaptiveInterpolation) adaptiveBody.body

def adaptiveMachine : Turing.TM2ComputableAux Bool Bool :=
  device (controllerEntry adaptiveInterpolation) adaptiveBody.body

theorem adaptiveBody_eq : Ctrl.body loop (.work .acc) adaptiveConsumer = adaptiveBody := rfl

noncomputable def adaptiveBudget (I : Input) :=
  Loop.ordersCost I (adaptiveConsumer.roundCost I) + (9*I.n*I.n + 9*I.n + 27)

/-- One run to the halted configuration, with only the canonical answer
remaining on the stacks. The budget depends on the computed core. -/
theorem adaptiveTrace (I : Input) :
    ∃ steps, Trace adaptiveCode (some .header) (slots (encodeInput I) [] [] [])
      none (slots [] [] [] (encodeCount (HasseVertexCoverFPT.count I))) steps ∧
      steps ≤ adaptiveBudget I := by
  have body : RunsLE adaptiveBody (start I)
      (slots [] [] (enc (Points.interpWidth I.n) (HasseVertexCoverFPT.count I)).reverse [])
      (Ctrl.cost loop (.work .acc) adaptiveConsumer I) := by
    rw [← adaptiveBody_eq]
    exact Ctrl.body_runs loop (.work .acc) loop_inj rfl rfl
      (controller_disjoint (.work .acc) (by simp)) ⟨.acc, rfl⟩ adaptiveConsumer I
  obtain ⟨t, ht, run⟩ := body
  have tr := adaptiveBody.wrap_word (controllerEntry adaptiveInterpolation)
    (controllerEntry_eq adaptiveInterpolation) I run
    (Routines.value_enc_nat _ _ (Points.interpWidth_count I))
  rw [enc_length] at tr
  refine ⟨_, tr, (Nat.add_le_add_right (Nat.add_le_add_right ht (I.n+1))
    (Points.interpWidth I.n+1)).trans_eq ?_⟩
  exact controllerBudget_eq adaptiveConsumer I rfl rfl rfl

end HasseCounting.Stack.SampleSweep
