import HasseDrainHalt
import HasseEdgeLiteral

/-! Transfer the published budgets to executable suffixes of the
original programs. The length of the remaining unary stack can be
chosen independently of the fuel and of the caller's accumulator. -/
namespace HasseCounting.Stack.SampleSweep.Segment
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

def EdgeDrain (m p o : ℕ) : Prop :=
  let I := oneEdge m
  ∀ r ≤ m+60555267, ∀ fuel,
    drainLiteral pairedSite I p r fuel = literal pairedCode I fuel ∧
    drainLiteral adaptiveSite I (p+11) r fuel = literal adaptiveCode I fuel ∧
    ∀ d : Cut, d.index = 1 →
      drainTrial I d (p-o) r fuel = Replay.flowTrial pairedInterpolation (callCells I d) fuel

theorem edge_drain_of_budgets {m p o : ℕ} (h : EdgeBudgets m p)
    (controller : outsideTicks (oneEdge m) = o) : EdgeDrain m p o := by
  have times := edge_clocks h
  have total := (edge_times m).1
  rw [times.1, controller] at total
  have size : (Reader.retained (oneEdge m)).length = m+60555267 := by
    have two : (Exec.core (oneEdge m)).length = 2 := by simp [edge_core]
    rw [← Reader.tableNodes_eq, two, Reader.edge_node_count]
    change m+3+60555264 = m+60555267
    omega
  have proper := oneEdge_proper m
  dsimp only [EdgeDrain]
  intro r hr fuel
  rw [← size] at hr
  obtain ⟨left, right⟩ := drain_both _ proper.1 proper.2 times.1 times.2 hr fuel
  refine ⟨left, right, ?_⟩
  intro d hd
  have valid : Valid (oneEdge m) d := by rw [Valid, hd]; exact edge_trial m
  refine drain_trial _ _ valid ?_ hr fuel
  rw [literalCost_eq (interpolation_clock (oneEdge m)) valid]
  change interpolationTicks (oneEdge m) d.index = p-o
  rw [hd]
  omega

end HasseCounting.Stack.SampleSweep.Segment
