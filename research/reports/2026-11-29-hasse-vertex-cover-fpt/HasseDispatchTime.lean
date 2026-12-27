import HasseCoreDispatch
import HassePairedTime

/-! The same controller has a small explicit budget on every input
with cover number zero and a uniform quartic bound on all inputs. -/
namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

/-- This is a budget, including the cover search, not an exact clock. -/
def emptyBudget (n : ℕ) :=
  44*n^5 + 79*n^4 + 147*n^3 + 160*n^2 + 157*n + 285

theorem emptyBudget_eq (I : Input) (hk : hasCoverAtMost I 0) :
    adaptiveBudget I = emptyBudget I.n := by
  have h := (emptyCore_iff I).mpr hk
  have ids : (Odometer.ids (Exec.core I)).sum = 0 := by
    rw [List.length_eq_zero_iff.mp h]
    rfl
  let w := Points.interpWidth I.n
  change Loop.ordersCost I (adaptiveInterpCost I +
    (I.n + types (Exec.core I).length + 1) * (16*w + 23 + Routines.mulCost w) + 8*w + 8) +
    (9*I.n*I.n + 9*I.n + 27) = _
  rw [adaptiveInterpCost, ite_eq_left h, Cons.mulCost_eq]
  unfold Loop.ordersCost Loop.bodyCost
  rw [ids, h]
  unfold Odometer.setupCost Loop.sweepCost
  rw [pow_zero]
  unfold Census.censusCost Census.initCost Census.labelCost Census.stepCost
  unfold Cover.coverCost Cover.initCost Cover.scanCost Cover.rowCost Cover.pairCost Cover.interCost
    Cover.listCost Cover.markCost Cover.readCost Cover.bumpCost
  unfold emptyBudget shortcutCost types w Points.interpWidth
  ring

/-- Keep one linear factor in label count instead of rounding the
fifth power up to a sixth when writing the bound in bits. -/
theorem emptyBudget_le (I : Input) :
    emptyBudget I.n ≤ 285 * (I.n+1) * (encodeInput I).length^2 := by
  rw [input_length]
  unfold emptyBudget
  ring_nf
  omega

theorem adaptiveMachine_empty (I : Input) (hk : hasCoverAtMost I 0) :
    Nonempty (Turing.TM2OutputsInTime adaptiveMachine.tm (encodeInput I)
      (some (encodeCount I.n.factorial)) (emptyBudget I.n)) := by
  obtain ⟨_, tr, bound⟩ := adaptiveTrace I
  rw [emptyBudget_eq I hk] at bound
  rw [emptyCore_count I ((emptyCore_iff I).mpr hk)] at tr
  exact Trace.outputs (e := controllerEntry adaptiveInterpolation) (p := adaptiveBody.body)
    tr bound

/-- At zero labels the empty test succeeds first. The extra four
constant transitions of fullCost are charged only at positive sizes. -/
theorem adaptiveInterp_le (I : Input) :
    adaptiveInterpCost I ≤ pairedInterpStage.cost I + 11 * (I.n+1)^2 := by
  have empty : shortcutCost I.n ≤ 11 * (I.n+1)^2 := by
    unfold shortcutCost
    ring_nf
    omega
  have full : I.n ≠ 0 → fullCost I.n ≤ 11 * (I.n+1)^2 := by
    intro ne
    unfold fullCost shortcutCost
    ring_nf
    omega
  have probe : probeCost I.n ≤ 11 * (I.n+1)^2 := by
    unfold probeCost
    ring_nf
    omega
  unfold adaptiveInterpCost
  split_ifs with e f
  · exact empty.trans (Nat.le_add_left _ _)
  · exact (full (fun z => e (f.trans z))).trans (Nat.le_add_left _ _)
  · exact Nat.add_le_add_left probe _

noncomputable def adaptiveRoundFactor (k : ℕ) := pairedRoundFactor k + 11

theorem adaptiveRound_labels (I : Input) {k : ℕ} (hk : hasCoverAtMost I k) :
    adaptiveConsumer.roundCost I ≤ adaptiveRoundFactor k * (I.n+1)^8 := by
  have delta := adaptiveInterp_le I
  have cmp : adaptiveConsumer.roundCost I ≤ pairedConsumer.roundCost I + 11 * (I.n+1)^2 := by
    let w := Points.interpWidth I.n
    let weight := (I.n + types (Exec.core I).length + 1) * (16*w + 23 + Routines.mulCost w)
    change adaptiveInterpCost I + weight + 8*w + 8 ≤
      pairedInterpStage.cost I + weight + 8*w + 8 + 11 * (I.n+1)^2
    omega
  rw [adaptiveRoundFactor, Nat.add_mul]
  exact cmp.trans (Nat.add_le_add (pairedRound_labels I hk)
    (Nat.mul_le_mul_left 11 (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide))))

noncomputable def adaptiveFactor (k : ℕ) := Ctrl.ordFactor k (adaptiveRoundFactor k) + 27

theorem adaptiveFactor_prim : Nat.Primrec adaptiveFactor :=
  plus (Ctrl.ordFactor_primitive adaptiveRoundFactor
    (plus pairedRoundFactor_prim (Nat.Primrec.const 11))) (Nat.Primrec.const 27)

theorem adaptiveBudget_labels (I : Input) {k : ℕ} (hk : hasCoverAtMost I k) :
    adaptiveBudget I ≤ adaptiveFactor k * (I.n+1)^8 := by
  have outer : 9*I.n*I.n + 9*I.n + 27 ≤ 27 * (I.n+1)^2 := by
    ring_nf
    omega
  rw [adaptiveBudget, adaptiveFactor, Nat.add_mul]
  exact Nat.add_le_add (ordersCost_labels I hk (adaptiveRound_labels I hk))
    (raise outer (Nat.succ_pos _) (show 2 ≤ 8 by decide))

/-- The input length appears only after bounding the entire budget.
The two size conversions apply to this very same program and trace. -/
theorem adaptiveBudget_bits (I : Input) {k : ℕ} (hk : hasCoverAtMost I k) :
    adaptiveBudget I ≤ adaptiveFactor k * 4 * (encodeInput I).length^4 ∧
    adaptiveBudget I ≤ adaptiveFactor k * 2 * ((encodeInput I).length+1)^4 := by
  have le := adaptiveBudget_labels I hk
  rw [Nat.mul_assoc (adaptiveFactor k) 4, Nat.mul_assoc (adaptiveFactor k) 2]
  exact ⟨le.trans (Nat.mul_le_mul_left _ (labels_eight_raw I)),
    le.trans (Nat.mul_le_mul_left _ (labels_eight_input I))⟩

theorem adaptiveMachine_raw (I : Input) {k : ℕ} (hk : hasCoverAtMost I k) :
    Nonempty (Turing.TM2OutputsInTime adaptiveMachine.tm (encodeInput I)
      (some (encodeCount (HasseVertexCoverFPT.count I)))
      (adaptiveFactor k * 4 * (encodeInput I).length^4)) := by
  obtain ⟨_, tr, bound⟩ := adaptiveTrace I
  exact Trace.outputs (e := controllerEntry adaptiveInterpolation) (p := adaptiveBody.body)
    tr (bound.trans (adaptiveBudget_bits I hk).1)

theorem adaptiveCountingTime : BooleanTime 4 := by
  refine ⟨adaptiveMachine, fun _ => ⟨Equiv.refl Bool⟩, (fun k => adaptiveFactor k * 2),
    HasseCounting.times adaptiveFactor_prim (Nat.Primrec.const 2), ?_⟩
  intro I k hk
  obtain ⟨_, tr, bound⟩ := adaptiveTrace I
  have input : (encodeInput I).map adaptiveMachine.inputAlphabet.symm = encodeInput I := List.map_id _
  have output : (encodeCount (HasseVertexCoverFPT.count I)).map adaptiveMachine.outputAlphabet.symm =
      encodeCount (HasseVertexCoverFPT.count I) := List.map_id _
  rw [input, output]
  exact Trace.outputs (e := controllerEntry adaptiveInterpolation) (p := adaptiveBody.body)
    tr (bound.trans (adaptiveBudget_bits I hk).2)

theorem adaptiveCountingFPT : HasseCoverCountingFPT := adaptiveCountingTime.original

end HasseCounting.Stack.SampleSweep
