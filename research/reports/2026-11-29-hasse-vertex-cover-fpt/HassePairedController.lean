import HasseFramedTime
import HassePairedRun

/-! The concrete counting program, from the first header bit to halt.
The interpolation subflow is shared by the uniform grid implementation
and the version that handles an empty core directly. -/
namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT Reg
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

/-- The order filter runs this once per surviving tuple. -/
def roundWith (interpolate : Flow Bus) : Flow Bus :=
  let weight := Arith.factorialsFlow unit (loop .census) (slot z) (.work .wd)
    (slot tmp) (slot aux) (slot save) (slot one) (slot point) (.work .out)
    (slot base) (slot total)
  let add := Cons.addToFlow unit (.work .out) (.work .acc) (slot tmp)
  .seq (.seq interpolate weight) add

/-- The executable wiring uses no cost functions or mathematical oracles. -/
def controllerWith (interpolate : Flow Bus) : Flow Bus :=
  let pre := Flow.seq (Points.interpWidthFlow loop layout (.work .wd))
    (Arith.zeroWord (.work .wd) (.work .spare) (.work .acc))
  Ctrl.bodyOf loop (.work .acc) pre (roundWith interpolate) (dropAll (.work .wd))

/-- The first label is the fork in the copy of the unary header. -/
def controllerEntry (interpolate : Flow Bus) : (controllerWith interpolate).Lbl :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ()))))

theorem controllerEntry_eq (interpolate : Flow Bus) :
    (controllerWith interpolate).entry Label.body Label.trim =
      Label.body (controllerEntry interpolate) := rfl

def pairedBody : Flow Bus := controllerWith pairedInterpolation

def pairedCode : Program Bus (Label pairedBody.Lbl) :=
  framed (controllerEntry pairedInterpolation) pairedBody.body

def pairedMachine : Turing.TM2ComputableAux Bool Bool :=
  device (controllerEntry pairedInterpolation) pairedBody.body

noncomputable def pairedInterpStage : Cons.Interp Bus loop (.work .wd) (.work .out) :=
  let p := Points.pointOf (stage pairedPrograms)
  Points.makeInterp p loop_inj (Points.interpWidthFlow loop layout (.work .wd))
    Points.interpWidthCost (Points.interpWidth_runs p) Points.interpWidth_pos Points.interpWidth_count

noncomputable def pairedTerm : Cons.Term Bus loop (.work .wd) (.work .out) :=
  Cons.makeTerm pairedInterpStage unit (slot z) (slot tmp) (slot aux) (slot save)
    (slot one) (slot point) (slot base) (slot total) (by decide) factorial_scratch

noncomputable def pairedConsumer : Ctrl.Consumer Private loop (.work .acc) :=
  Cons.makeConsumer loop_inj rfl rfl pairedTerm (.work .spare) (.work .acc) (slot tmp) unit
    controller_work controller_disjoint (by decide) accumulator_fresh addition_scratch

theorem pairedBody_eq : Ctrl.body loop (.work .acc) pairedConsumer = pairedBody := rfl

/-- Share the exact outer budget across consumers with the same
output width, preparation and cleanup. Only the round cost varies. -/
theorem controllerBudget_eq (c : Ctrl.Consumer Private loop (.work .acc)) (I : Input)
    (hw : c.width I.n = Points.interpWidth I.n)
    (hp : c.preCost I = Points.interpWidthCost I.n + 3 * Points.interpWidth I.n + 2)
    (hd : c.postCost I = Points.interpWidth I.n + 1) :
    Ctrl.cost loop (.work .acc) c I + (I.n+1) + (Points.interpWidth I.n+1) =
      Loop.ordersCost I (c.roundCost I) + (9*I.n*I.n + 9*I.n + 27) := by
  have matrix : (comparisonBits I).length = I.n * I.n := by
    simp [comparisonBits, Exec.matrix_flat]
  unfold Ctrl.cost
  rw [hp, hd, matrix, hw, enc_length]
  unfold Points.interpWidth Points.interpWidthCost Layout.mulUCost
  ring

noncomputable def pairedBodyCost (I : Input) := Ctrl.cost loop (.work .acc) pairedConsumer I

/-- All stacks except the value port are empty before trimming. -/
theorem pairedBody_runs (I : Input) :
    RunsLE pairedBody (start I)
      (slots [] [] (enc (Points.interpWidth I.n) (HasseVertexCoverFPT.count I)).reverse [])
      (pairedBodyCost I) := by
  rw [← pairedBody_eq]
  exact Ctrl.body_runs loop (.work .acc) loop_inj rfl rfl
    (controller_disjoint (.work .acc) (by simp)) ⟨.acc, rfl⟩ pairedConsumer I

/-- The input alone determines the run. Its cost can subsequently be
bounded using any witness to the cover bound. -/
theorem pairedTrace (I : Input) :
    ∃ t, t ≤ pairedBodyCost I ∧
      Trace pairedCode (some .header) (slots (encodeInput I) [] [] [])
        none (slots [] [] [] (encodeCount (HasseVertexCoverFPT.count I)))
        (t + (I.n+1) + (Points.interpWidth I.n+1)) := by
  obtain ⟨t, ht, run⟩ := pairedBody_runs I
  have tr := pairedBody.wrap_word (controllerEntry pairedInterpolation)
    (controllerEntry_eq pairedInterpolation) I run
    (Routines.value_enc_nat _ _ (Points.interpWidth_count I))
  rw [enc_length] at tr
  exact ⟨t, ht, tr⟩

end HasseCounting.Stack.SampleSweep
