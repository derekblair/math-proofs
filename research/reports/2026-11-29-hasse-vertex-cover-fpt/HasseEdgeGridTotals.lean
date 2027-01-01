import HasseEdgeInspections
import HasseEdgeFixed

/-! The same retained-point sum enters all four grid clocks with
coefficient one. The three successive differences are numerical. -/
namespace HasseCounting.Stack.SampleSweep.Segment
set_option maxHeartbeats 1600000

theorem edge_grid_3 :
    gridTicks 2 3 = 710165170465262000342192978781978 + edgeTail := by
  have step (t : ℕ) (prior : Layout.gridInspections 2 3 = 319706126567308333380 + t) :
      gridTicks 2 3 = 710165170465262000342192978781978 + t := by
    rewrite [gridTicks_formula, edge_fixed_3, prior, ← Nat.add_assoc]
    rfl
  exact step edgeTail edge_inspections_3

theorem edge_grid_4 :
    gridTicks 2 4 = 710165205647893852110978430746098 + edgeTail := by
  have step (t : ℕ) (prior : Layout.gridInspections 2 4 = 319706137126458983547 + t) :
      gridTicks 2 4 = 710165205647893852110978430746098 + t := by
    rewrite [gridTicks_formula, edge_fixed_4, prior, ← Nat.add_assoc]
    rfl
  exact step edgeTail edge_inspections_4

theorem edge_grid_5 :
    gridTicks 2 5 = 710165240830526865879455461303268 + edgeTail := by
  have step (t : ℕ) (prior : Layout.gridInspections 2 5 = 319706147685609787336 + t) :
      gridTicks 2 5 = 710165240830526865879455461303268 + t := by
    rewrite [gridTicks_formula, edge_fixed_5, prior, ← Nat.add_assoc]
    rfl
  exact step edgeTail edge_inspections_5

theorem edge_grid_6 :
    gridTicks 2 6 = 710165276013161041647643259555861 + edgeTail := by
  have step (t : ℕ) (prior : Layout.gridInspections 2 6 = 319706158244760787208 + t) :
      gridTicks 2 6 = 710165276013161041647643259555861 + t := by
    rewrite [gridTicks_formula, edge_fixed_6, prior, ← Nat.add_assoc]
    rfl
  exact step edgeTail edge_inspections_6

theorem edge_grid_increments :
    gridTicks 2 4 = gridTicks 2 3 + 35182631851768785451964120 ∧
    gridTicks 2 5 = gridTicks 2 4 + 35182633013768477030557170 ∧
    gridTicks 2 6 = gridTicks 2 5 + 35182634175768187798252593 := by
  rewrite [edge_grid_3, edge_grid_4, edge_grid_5, edge_grid_6]
  generalize edgeTail = x
  omega

end HasseCounting.Stack.SampleSweep.Segment
