import HassePairedController

/-! Bound one concrete trace in label count, including preparation,
factorial weighting, accumulation, cleanup and both protocol scans.
Only the final step uses the length of the encoded comparison table. -/
namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

noncomputable def pairedRoundFactor (k : ℕ) :=
  Points.gridFactor k + pointFactor pairedPrograms k + 4*(2*k+1)^2*82 + 24

theorem pairedRoundFactor_prim : Nat.Primrec pairedRoundFactor :=
  plus (plus pairedInterpolation_prim
    (HasseCounting.times (HasseCounting.times (Nat.Primrec.const 4)
      (power (plus (HasseCounting.times (Nat.Primrec.const 2) Nat.Primrec.id)
        (Nat.Primrec.const 1)) (Nat.Primrec.const 2))) (Nat.Primrec.const 82)))
    (Nat.Primrec.const 24)

/-- The pair width is cubic, but the factorials and the accumulator
use the shorter output word of n²+2 bits. -/
theorem pairedRound_labels (I : Input) {k : ℕ} (hk : hasCoverAtMost I k) :
    pairedConsumer.roundCost I ≤ pairedRoundFactor k * (I.n+1)^8 := by
  have hh : (Exec.core I).length ≤ 2*k := by
    rw [(Exec.core_perm I).length_eq, Finset.length_toList]
    exact chosen_le hk
  have point := pointCost_labels pairedPrograms I k hk
  rw [pairedPrograms_degree] at point
  have weight := Cons.factor_bound (ww := 2) (F := 2) hh (Ctrl.types_le _)
    (Points.interpWidth_le I.n)
  have add : 8 * Points.interpWidth I.n + 8 ≤ 24 * (I.n+1)^2 := by
    unfold Points.interpWidth
    ring_nf
    omega
  let w := Points.interpWidth I.n
  change Layout.gridOfCost (Exec.core I).length I.n + (Points.pointOf (stage pairedPrograms)).cost I +
    (I.n + types (Exec.core I).length + 1) * (16*w + 23 + Routines.mulCost w) + 8*w + 8 ≤ _
  rw [Nat.add_assoc _ (8*w) 8, pairedRoundFactor, Nat.add_mul _ 24,
    Nat.add_mul _ (4*(2*k+1)^2*82), Nat.add_mul (Points.gridFactor k)]
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (raise (Points.gridOfCost_labels I hk) (Nat.succ_pos _) (show 3 ≤ 8 by decide))
      point)
    (raise weight (Nat.succ_pos _) (show 5 ≤ 8 by decide)))
    (raise add (Nat.succ_pos _) (show 2 ≤ 8 by decide))

/-- The number of round invocations depends on the cover parameter.
The cover search itself contributes a fifth power in labels. -/
theorem pairedOrders_labels (I : Input) {k : ℕ} (hk : hasCoverAtMost I k) :
    Loop.ordersCost I (pairedConsumer.roundCost I) ≤
      Ctrl.ordFactor k (pairedRoundFactor k) * (I.n+1)^8 := by
  have scan : (I.n+1)^5 ≤ (I.n+1)^8 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  refine (Ctrl.ordersCost_le I hk).trans ?_
  calc
    _ ≤ ((2*k)^(2*k)+1) * (2^31 *
          ((2*k+1)^6 * (I.n+1)^8 + pairedRoundFactor k * (I.n+1)^8)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.add_le_add (Nat.mul_le_mul_left _ scan) (pairedRound_labels I hk)))
    _ = _ := by unfold Ctrl.ordFactor; ring

/-- Expand the actual controller budget, retaining the order loop as a
single summand. The outer scans include the false delimiter and halt. -/
theorem pairedCost_eq (I : Input) :
    pairedBodyCost I + (I.n+1) + (Points.interpWidth I.n+1) =
      Loop.ordersCost I (pairedConsumer.roundCost I) + (9*I.n*I.n + 9*I.n + 27) := by
  have matrix : (comparisonBits I).length = I.n * I.n := by
    simp [comparisonBits, Exec.matrix_flat]
  unfold pairedBodyCost Ctrl.cost
  rw [matrix, enc_length]
  let w := Points.interpWidth I.n
  change Points.interpWidthCost I.n + 3*w + 2 + Loop.ordersCost I (pairedConsumer.roundCost I) +
    (w+1) + (I.n*I.n+1) + (I.n+1) + w + 1 + (I.n+1) + (w+1) = _
  unfold w Points.interpWidth Points.interpWidthCost Layout.mulUCost
  ring

noncomputable def pairedFactor (k : ℕ) := Ctrl.ordFactor k (pairedRoundFactor k) + 27

theorem pairedFactor_prim : Nat.Primrec pairedFactor :=
  plus (Ctrl.ordFactor_primitive pairedRoundFactor pairedRoundFactor_prim) (Nat.Primrec.const 27)

theorem pairedCost_labels (I : Input) {k : ℕ} (hk : hasCoverAtMost I k) :
    pairedBodyCost I + (I.n+1) + (Points.interpWidth I.n+1) ≤ pairedFactor k * (I.n+1)^8 := by
  have outer : 9*I.n*I.n + 9*I.n + 27 ≤ 27 * (I.n+1)^2 := by
    ring_nf
    omega
  rw [pairedCost_eq, pairedFactor, Nat.add_mul]
  exact Nat.add_le_add (pairedOrders_labels I hk)
    (raise outer (Nat.succ_pos _) (show 2 ≤ 8 by decide))

/-- The same transition count satisfies all three bounds for every
cover bound. In particular the machine has no parameter input. -/
theorem pairedTrace_bounds (I : Input) :
    ∃ steps, Trace pairedCode (some .header) (slots (encodeInput I) [] [] [])
      none (slots [] [] [] (encodeCount (HasseVertexCoverFPT.count I))) steps ∧
      ∀ k, hasCoverAtMost I k →
        steps ≤ pairedFactor k * (I.n+1)^8 ∧
        steps ≤ pairedFactor k * 4 * (encodeInput I).length^4 ∧
        steps ≤ pairedFactor k * 2 * ((encodeInput I).length+1)^4 := by
  obtain ⟨t, ht, tr⟩ := pairedTrace I
  refine ⟨_, tr, ?_⟩
  intro k hk
  have le := (Nat.add_le_add_right (Nat.add_le_add_right ht (I.n+1))
    (Points.interpWidth I.n+1)).trans (pairedCost_labels I hk)
  refine ⟨le, le.trans ?_, le.trans ?_⟩
  · rw [Nat.mul_assoc (pairedFactor k) 4]
    exact Nat.mul_le_mul_left _ (labels_eight_raw I)
  · rw [Nat.mul_assoc (pairedFactor k) 2]
    exact Nat.mul_le_mul_left _ (labels_eight_input I)

/-- Quartic time in the actual number of bits on the source stack. -/
theorem pairedMachine_raw (I : Input) {k : ℕ} (hk : hasCoverAtMost I k) :
    Nonempty (Turing.TM2OutputsInTime pairedMachine.tm (encodeInput I)
      (some (encodeCount (HasseVertexCoverFPT.count I)))
      (pairedFactor k * 4 * (encodeInput I).length^4)) := by
  obtain ⟨_, tr, bound⟩ := pairedTrace_bounds I
  exact Trace.outputs (e := controllerEntry pairedInterpolation) (p := pairedBody.body)
    tr (bound k hk).2.1

/-- Instantiate the original size convention with the named machine. -/
theorem pairedCountingTime : BooleanTime 4 := by
  refine ⟨pairedMachine, fun _ => ⟨Equiv.refl Bool⟩, (fun k => pairedFactor k * 2),
    HasseCounting.times pairedFactor_prim (Nat.Primrec.const 2), ?_⟩
  intro I k hk
  obtain ⟨_, tr, bound⟩ := pairedTrace_bounds I
  have input : (encodeInput I).map pairedMachine.inputAlphabet.symm = encodeInput I := List.map_id _
  have output : (encodeCount (HasseVertexCoverFPT.count I)).map pairedMachine.outputAlphabet.symm =
      encodeCount (HasseVertexCoverFPT.count I) := List.map_id _
  rw [input, output]
  exact Trace.outputs (e := controllerEntry pairedInterpolation) (p := pairedBody.body)
    tr (bound k hk).2.2

end HasseCounting.Stack.SampleSweep
