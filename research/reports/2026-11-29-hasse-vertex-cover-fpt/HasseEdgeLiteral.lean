import HasseEdgePrefixes
import HasseEdgeOutputs

/-! Exact cutoffs of the unmodified observers on a single edge.
The standalone call returns the coefficient before the controller
multiplies by the census factorials. These are deductions from traces.
No observer is evaluated through halt here. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

private theorem edge_trial (m : ℕ) :
    1 < Loop.rounds (oneEdge m) ∧ Loop.valid (oneEdge m) 1 = true := by
  have h : 1 ∈ Loop.indices (oneEdge m) := by simp [edge_indices]
  rw [Loop.indices, List.mem_filter, List.mem_range] at h
  exact h

/-- The only surviving order contributes the full count. Its third
type contains all m+1 isolated labels, so divide by their factorial
to recover the integer that interpolation delivers. -/
theorem edge_interpolation_value (m : ℕ) :
    ConvolutionReplay.sparseValue (Points.order (oneEdge m) 1) =
      (m+3).factorial / 2 / (m+1).factorial := by
  have term : contribution (oneEdge m) 1 = count (oneEdge m) := by
    rw [contribution_eq, ← Ctrl.terms_eq,
      Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (edge_trial m).1)]
    · rw [ite_eq_left (edge_trial m).2, Points.order]
    · intro j hj ne
      refine ite_eq_right ?_
      intro yes
      have mem : j ∈ Loop.indices (oneEdge m) := by
        rw [Loop.indices, List.mem_filter, List.mem_range]
        exact ⟨Finset.mem_range.mp hj, yes⟩
      rw [edge_indices, List.mem_singleton] at mem
      exact ne mem
  have factor : (∏ t, (Exec.tally (Points.order (oneEdge m) 1) t).factorial) =
      (m+1).factorial := by
    apply Nat.cast_injective (R := ℤ)
    unfold Points.order
    rw [Nat.cast_prod, ← Term.factProd_round (oneEdge m) 1, edge_population]
    simp [Arith.factProd]
  simp only [contribution, factor] at term
  rw [← oneEdge_count, ← term, Nat.mul_div_cancel _ (Nat.factorial_pos _)]

/-- At every fuel, test both controllers from the header and the
standalone interpolation from the serialized caller store. The latter
preserves all other stacks, including any incoming accumulator.
Its private halt is discounted by flowTrial. -/
def EdgeLiteral (m p o r c : ℕ) : Prop :=
  let I := oneEdge m
  (∀ fuel,
    literal pairedCode I fuel = (if p ≤ fuel then some ⟨encodeCount c, p, []⟩ else none) ∧
    literal adaptiveCode I fuel =
      (if p+11 ≤ fuel then some ⟨encodeCount c, p+11, []⟩ else none)) ∧
  ∀ d : Cut, d.index = 1 → ∀ fuel,
    Replay.flowTrial pairedInterpolation (callCells I d) fuel =
      if p-o ≤ fuel then some (p-o, Function.update (before I d) (.work .out)
        (enc (Points.interpWidth I.n) r)) else none

theorem edge_literal_of_budgets {m p o r c : ℕ} (h : EdgeBudgets m p)
    (controller : outsideTicks (oneEdge m) = o)
    (value : (m+3).factorial / 2 / (m+1).factorial = r)
    (answer : (m+3).factorial / 2 = c) :
    EdgeLiteral m p o r c := by
  have times := edge_clocks h
  have total := (edge_times m).1
  rw [times.1, controller] at total
  have price : interpolationTicks (oneEdge m) 1 = p-o := by omega
  have word := (oneEdge_count m).trans answer
  have proper := oneEdge_proper m
  obtain ⟨t, _, a, b⟩ := proper_traces (oneEdge m) proper.1 proper.2
  have left := (doubling_spec (paired_reaches _) (literal_cutoff a)).1
  have right := (doubling_spec (adaptive_reaches _) (literal_cutoff b)).1
  have lp : t = p := (congrArg Schedule.last left).symm.trans times.1
  have lq : t + (Exec.candidates (oneEdge m)).card * offset (oneEdge m) = p+11 :=
    (congrArg Schedule.last right).symm.trans times.2
  rw [lp, word] at a
  rw [lq, word] at b
  refine ⟨fun fuel => ⟨literal_cutoff a fuel, literal_cutoff b fuel⟩, ?_⟩
  intro d hd fuel
  have valid : Valid (oneEdge m) d := by
    rw [Valid, hd]
    exact edge_trial m
  have run := interpolation_clock (oneEdge m) d valid
  change Runs pairedInterpolation (before (oneEdge m) d) (afterCall (oneEdge m) d)
    (interpolationTicks (oneEdge m) d.index) at run
  rw [afterCall, resultWord, hd, price, edge_interpolation_value, value] at run
  exact Replay.flowTrial_cutoff run (callCells_eq _ _) fuel

theorem edge_literal_predictions (rest : edgeRemainder = 186901709434827) :
    EdgeLiteral 0 edgePaired3 4810 3 3 ∧ EdgeLiteral 1 edgePaired4 9323 6 12 ∧
    EdgeLiteral 2 edgePaired5 18074 10 60 ∧ EdgeLiteral 3 edgePaired6 34024 15 360 := by
  obtain ⟨a, b, c, d⟩ := edge_absolute_predictions rest
  obtain ⟨oa, ob, oc, od⟩ := edge_outside_prices
  exact ⟨edge_literal_of_budgets a oa (by decide) (by decide),
    edge_literal_of_budgets b ob (by decide) (by decide),
    edge_literal_of_budgets c oc (by decide) (by decide),
    edge_literal_of_budgets d od (by decide) (by decide)⟩

end HasseCounting.Stack.SampleSweep.Segment
