import HasseEdgePositiveTotal
import HasseEdgePacked
import HasseEdgeDrain

/-! Specialize the clock and observer results without a numerical
hypothesis. The kernel comparisons belong to the imported batches.
No execution of a controller through halt is used. -/
namespace HasseCounting.Stack
set_option maxHeartbeats 2000000

theorem edge_remainder_exact : edgeRemainder = 186901709434827 :=
  edge_remainder_iff.mpr Minor.Tails.positive_bits

theorem edge_tail_exact : edgeTail = 189863551316776 := by
  rewrite [edge_tail_split, edge_remainder_exact]; rfl

theorem edge_bit_test (B : ℕ) : edgeBitTest B = true :=
  (edge_bit_test_iff B).mpr edge_remainder_exact

namespace SampleSweep.Segment

theorem edge_grids_exact :
    gridTicks 2 3 = 710165170465262000532056530098754 ∧
    gridTicks 2 4 = 710165205647893852300841982062874 ∧
    gridTicks 2 5 = 710165240830526866069319012620044 ∧
    gridTicks 2 6 = 710165276013161041837506810872637 := by
  rw [edge_grid_3, edge_grid_4, edge_grid_5, edge_grid_6, edge_tail_exact]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Discharge the earlier four assumptions from the certificate route. -/
theorem edge_grid_residues : GridResidues :=
  edge_windows_iff.mpr edge_remainder_exact

theorem edge_budgets_exact :
    EdgeBudgets 0 edgePaired3 ∧ EdgeBudgets 1 edgePaired4 ∧
    EdgeBudgets 2 edgePaired5 ∧ EdgeBudgets 3 edgePaired6 :=
  edge_absolute_predictions edge_remainder_exact

theorem edge_literal_exact :
    EdgeLiteral 0 edgePaired3 4810 3 3 ∧ EdgeLiteral 1 edgePaired4 9323 6 12 ∧
    EdgeLiteral 2 edgePaired5 18074 10 60 ∧ EdgeLiteral 3 edgePaired6 34024 15 360 :=
  edge_literal_predictions edge_remainder_exact

theorem edge_drain_exact :
    EdgeDrain 0 edgePaired3 4810 ∧ EdgeDrain 1 edgePaired4 9323 ∧
    EdgeDrain 2 edgePaired5 18074 ∧ EdgeDrain 3 edgePaired6 34024 := by
  obtain ⟨a, b, c, d⟩ := edge_budgets_exact
  obtain ⟨oa, ob, oc, od⟩ := edge_outside_prices
  exact ⟨edge_drain_of_budgets a oa, edge_drain_of_budgets b ob,
    edge_drain_of_budgets c oc, edge_drain_of_budgets d od⟩

end SampleSweep.Segment
end HasseCounting.Stack
