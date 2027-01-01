import HasseEmptyOrder
import HasseFullOrder
import HasseCoreProbe
import HassePairedController

/-! Test the core length on the controller before allocating the
grid or pair words. On empty and full cores only the word of one is needed.
The census, factorials, accumulation and protocol are common to all
paths. The machine has no flag to select a path from outside. -/
namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def unitCoefficient : Flow Bus :=
  Arith.oneWord (.work .wd) (slot .tmp) (.work .out)

def adaptiveInterpolation : Flow Bus :=
  .test (Odometer.emptyCode (loop .size)) unitCoefficient
    (ifFull unitCoefficient pairedInterpolation)

/-- One test plus the one-word builder at output width n²+2. -/
def shortcutCost (n : ℕ) := 3*(n*n+1)+7+1

/-- The empty test, the two-counter comparison and the flag pop. -/
def probeCost (n : ℕ) := 3*n+5

def fullCost (n : ℕ) := shortcutCost n + (3*n+4)

noncomputable def adaptiveInterpCost (I : Input) :=
  if (Exec.core I).length = 0 then shortcutCost I.n
  else if (Exec.core I).length = I.n then fullCost I.n
  else pairedInterpStage.cost I + probeCost I.n

theorem adaptiveInterpolation_runs (I : Input) (j : ℕ)
    (hj : j < Loop.rounds I) (hv : Loop.valid I j = true)
    (B : Store Bus) (hb : ∀ x ∈ scratch, B x = []) (ho : B (.work .out) = []) :
    RunsLE adaptiveInterpolation (rest I j B)
      (Function.update (rest I j B) (.work .out)
        (enc (Points.interpWidth I.n) (Cons.interpNat (Points.order I j))))
      (adaptiveInterpCost I) := by
  have test := Layout.emptyCode_unary (A := loop .size) (n := (Exec.core I).length)
    (s := rest I j B) rfl
  have tmp : rest I j B (slot .tmp) = [] :=
    hb (slot .tmp) (by simp [scratch_mem, slot])
  have one (coeff : Cons.interpNat (Points.order I j) = 1) :
      RunsLE unitCoefficient (rest I j B)
        (Function.update (rest I j B) (.work .out)
          (enc (Points.interpWidth I.n) (Cons.interpNat (Points.order I j))))
        (3*(I.n*I.n+1)+7) := by
    rw [coeff, Nat.cast_one]
    exact (Arith.oneWord_runs (W := Port.work Private.wd) (W' := slot .tmp)
      (A := .work .out) (by decide) (I.n*I.n+1) (s := rest I j B) rfl tmp ho).le le_rfl
  unfold adaptiveInterpolation adaptiveInterpCost
  by_cases h : (Exec.core I).length = 0
  · rw [decide_eq_true h] at test
    rw [ite_eq_left h]
    exact RunsLE.yes test (one (emptyCore_coefficient I j hj hv h))
  rw [decide_eq_false h] at test
  rw [ite_eq_right h]
  have a : rest I j B (slot .a) = [] := hb (slot .a) (by simp [scratch_mem, slot])
  have b : rest I j B (slot .b) = [] := hb (slot .b) (by simp [scratch_mem, slot])
  have branch (c : ℕ) := ifFull_runs (s := rest I j B) (h := (Exec.core I).length) (n := I.n)
    (c := c) (t := Function.update (rest I j B) (.work .out)
      (enc (Points.interpWidth I.n) (Cons.interpNat (Points.order I j))))
    (yes := unitCoefficient) (no := pairedInterpolation) rfl rfl a b
  by_cases f : (Exec.core I).length = I.n
  · rw [ite_eq_left f]
    refine RunsLE.mono (RunsLE.no test (branch (c := 3*(I.n*I.n+1)+7) ?_)) ?_
    · rw [ite_eq_left f]
      exact one (fullCore_coefficient I j hv f)
    · unfold fullCost shortcutCost
      omega
  · rw [ite_eq_right f]
    refine RunsLE.mono (RunsLE.no test (branch (c := pairedInterpStage.cost I) ?_)) ?_
    · rw [ite_eq_right f]
      exact pairedInterpStage.runs I j hj hv B hb ho
    · unfold probeCost
      omega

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
