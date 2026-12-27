import HasseCoreDispatch
import HasseFramedTime

/-! A computable budget through halt when every label belongs to the
core. The order sweep still tries n^n tuples. Only on this branch
can we charge this entire factor to the cover parameter. -/
namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

/-- Substitute h=n and charge n² for the sum of the label indices.
Count all tuples, including the failed order tests. -/
def fullBudget (n : ℕ) :=
  (42*n^5 + 75*n^4 + 116*n^3 + 91*n^2 + 56*n + 51) +
  n^n * (2*n^6 + 28*n^5 + 64*n^4 + 258*n^3 + 343*n^2 + 419*n + 238)

theorem adaptiveBudget_full (I : Input) (h : (Exec.core I).length = I.n) :
    adaptiveBudget I ≤ fullBudget I.n := by
  let n := I.n
  let w := Points.interpWidth n
  let weight := (n + types n + 1) * (16*w + 23 + Routines.mulCost w)
  let rc := fullCost n + weight + 8*w + 8
  let charge := fun S => Census.censusCost n S n (types n) + (rc + (n + types n + 1))
  have ids := Ctrl.ids_sum (Exec.core I)
  rw [h] at ids
  have interp : adaptiveInterpCost I ≤ fullCost n := by
    by_cases z : (Exec.core I).length = 0
    · rw [adaptiveInterpCost, ite_eq_left z]
      exact Nat.le_add_right _ _
    · exact le_of_eq (by rw [adaptiveInterpCost, ite_eq_right z, ite_eq_left h])
  have round : adaptiveConsumer.roundCost I ≤ rc := by
    change adaptiveInterpCost I +
      (n + types (Exec.core I).length + 1) * (16*w + 23 + Routines.mulCost w) + 8*w + 8 ≤ rc
    rw [h]
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right interp weight) (8*w)) 8
  have body : Loop.bodyCost I (adaptiveConsumer.roundCost I) ≤ charge (n*n) := by
    rw [Loop.bodyCost, h]
    exact Nat.add_le_add (Ctrl.censusCost_mono n _ _ n (types n) ids)
      (Nat.add_le_add_right round (n + types n + 1))
  have setup : Odometer.setupCost (Odometer.ids (Exec.core I)).sum n ≤
      Odometer.setupCost (n*n) n := by
    unfold Odometer.setupCost
    gcongr
  unfold adaptiveBudget Loop.ordersCost
  rw [h]
  calc
    _ ≤ Cover.coverCost n + Odometer.setupCost (n*n) n +
        Loop.sweepCost n (n*n) n (charge (n*n)) +
        (n*n + n*n + 3*n + 4) + (9*n*n + 9*n + 27) :=
      Nat.add_le_add_right (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add_left setup _) (Ctrl.sweepCost_mono n _ _ n _ _ ids body))
        (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right ids _) _) _)) _
    _ = fullBudget I.n := by
      unfold charge rc weight w
      rw [Cons.mulCost_eq]
      unfold Odometer.setupCost Loop.sweepCost
      unfold Census.censusCost Census.initCost Census.labelCost Census.stepCost
      unfold Cover.coverCost Cover.initCost Cover.scanCost Cover.rowCost Cover.pairCost Cover.interCost
        Cover.listCost Cover.markCost Cover.readCost Cover.bumpCost
      unfold n fullBudget fullCost shortcutCost types Points.interpWidth
      ring

def fullFactor (k : ℕ) := 51 + 238 * (2*k)^(2*k)

theorem fullFactor_prim : Nat.Primrec fullFactor :=
  plus (Nat.Primrec.const 51) (HasseCounting.times (Nat.Primrec.const 238)
    (power (HasseCounting.times (Nat.Primrec.const 2) Nat.Primrec.id)
      (HasseCounting.times (Nat.Primrec.const 2) Nat.Primrec.id)))

theorem fullBudget_bits (I : Input) (h : (Exec.core I).length = I.n)
    {k : ℕ} (hk : hasCoverAtMost I k) :
    fullBudget I.n ≤ fullFactor k * (encodeInput I).length^3 := by
  have le : I.n ≤ 2*k := by
    rw [← h, (Exec.core_perm I).length_eq, Finset.length_toList]
    exact chosen_le hk
  calc
    _ ≤ (51 + 238 * I.n^I.n) * (encodeInput I).length^3 := by
      rw [input_length]
      unfold fullBudget
      ring_nf
      omega
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left 238 (Ctrl.pow_self_le _ _ le)) 51)

theorem adaptiveMachine_full (I : Input) (h : (Exec.core I).length = I.n)
    {k : ℕ} (hk : hasCoverAtMost I k) :
    Nonempty (Turing.TM2OutputsInTime adaptiveMachine.tm (encodeInput I)
      (some (encodeCount (HasseVertexCoverFPT.count I)))
      (fullFactor k * (encodeInput I).length^3)) := by
  obtain ⟨_, tr, bound⟩ := adaptiveTrace I
  exact Trace.outputs (e := controllerEntry adaptiveInterpolation) (p := adaptiveBody.body)
    tr (bound.trans ((adaptiveBudget_full I h).trans (fullBudget_bits I h hk)))

end HasseCounting.Stack.SampleSweep
