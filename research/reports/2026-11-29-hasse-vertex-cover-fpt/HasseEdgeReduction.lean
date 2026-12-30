import HasseEdgeShared

/-! Separate the open numerical obligations on the one-edge family.
The exceptional roots at 2 and 4 are charged once each. The other
roots pay for both negative operands of the indicated divisions. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

def edgeRoot (m t : ℕ) :=
  let xs := Loop.roundCensus (oneEdge m) 1
  if xs.all (fun x => decide (x ≤ 1)) then unitRoot 2 (m+3) xs
  else arithmeticRoot 2 (m+3) t xs

def edgeExtra (m : ℕ) := m*(168+24)*2*(Reader.pairWidth 2 (m+3)+1)

def rootPattern (base extra t : ℕ) :=
  if t = 2 ∨ t = 4 then base else base + extra

/-- These are obligations on separate arithmetic expressions. The
last field concerns one point at a time and contains no grid sum. -/
structure EdgePrices (m grid base : ℕ) : Prop where
  gridCost : gridFixed 2 (m+3) +
    Layout.gridVisits 2 (m+3) (Minor.compactInspection (Layout.width 2 (m+3))) = grid
  point : ∀ t, 2 ≤ t → t ≤ Layout.points 2 (m+3) →
    edgeRoot m t = rootPattern base (edgeExtra m) t

private theorem edge_roots (m : ℕ) :
    arithmeticAt (oneEdge m) 1 = ((Reader.tableNodes 2 (m+3)).map (fun t => edgeRoot m t)).sum := by
  have core : (Exec.core (oneEdge m)).length = 2 := by rw [edge_core]; rfl
  have size : (oneEdge m).n = m+3 := rfl
  simp only [arithmeticAt, nodes, edgeRoot, core, size]
  by_cases h : (Loop.roundCensus (oneEdge m) 1).all (fun x => decide (x ≤ 1)) = true
  · simp only [ite_eq_left h, List.map_const', List.sum_replicate, smul_eq_mul]
  · simp only [ite_eq_right h, List.map_reverse, List.sum_reverse]

private theorem pattern_total (base extra k : ℕ) :
    ((List.range (k+3)).map fun j => rootPattern base extra (j+2)).sum =
      (k+3)*base + (k+1)*extra := by
  induction k with
  | zero =>
    rw [show List.range (0+3) = [0,1,2] by rfl]
    simp [rootPattern]
    ring
  | succ k ih =>
    have e : rootPattern base extra (k+3+2) = base + extra := by
      rw [rootPattern, ite_eq_right (by omega : ¬ (k+3+2 = 2 ∨ k+3+2 = 4))]
    rw [show k.succ+3 = k+3+1 by omega, List.range_succ, List.map_append,
      List.map_singleton, List.sum_append, List.sum_singleton, ih, e]
    ring

-- Keep the range symbolic when comparing the two lists of prices.
private theorem sum_pattern (m b c : ℕ)
    (point : ∀ t, 2 ≤ t → t ≤ m+3+1+c → edgeRoot m t = rootPattern b (edgeExtra m) t) :
    (((List.range (m+3+c)).map (· + 2)).map (fun t => edgeRoot m t)).sum =
      (m+c+3)*b + (m+c+1)*edgeExtra m := by
  rw [Nat.add_right_comm m 3 c, List.map_map, ← pattern_total]
  refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
  have hj' := List.mem_range.mp hj
  exact point (j+2) (by omega) (by omega)

theorem edge_root_total {m g b : ℕ} (prices : EdgePrices m g b) :
    arithmeticAt (oneEdge m) 1 =
      (m+60555264+3)*b + (m+60555264+1)*edgeExtra m := by
  rw [edge_roots, Reader.edge_nodes]
  exact sum_pattern m b 60555264 prices.point

def edgeTime (m o g b : ℕ) :=
  o + ((m+60555264+3)*b + (m+60555264+1)*edgeExtra m + (g + edgeCommon (m+3)))

def EdgeBudgets (m p : ℕ) : Prop :=
  let I := oneEdge m
  ∀ (fuel : ℕ) (word : List Bool),
    (Nonempty (Turing.TM2OutputsInTime pairedMachine.tm (encodeInput I) (some word) fuel) ↔
      p ≤ fuel ∧ word = encodeCount (count I)) ∧
    (Nonempty (Turing.TM2OutputsInTime adaptiveMachine.tm (encodeInput I) (some word) fuel) ↔
      p+11 ≤ fuel ∧ word = encodeCount (count I))

theorem edge_budgets {m o g b : ℕ} (controller : outsideTicks (oneEdge m) = o)
    (prices : EdgePrices m g b) :
    EdgeBudgets m (edgeTime m o g b) := by
  have core : (Exec.core (oneEdge m)).length = 2 := by rw [edge_core]; rfl
  have grid : gridTicks 2 (m+3) = g := (gridTicks_compact 2 (m+3)).trans prices.gridCost
  obtain ⟨p, a⟩ := edge_times m
  rw [paired_time, controller, interpolationTicks, ite_eq_left (oneEdge_proper m).1,
    core, edge_root_total prices, edge_shared, show (oneEdge m).n = m+3 from rfl,
    grid] at p
  have eq : pairedTicks (oneEdge m) = edgeTime m o g b := p
  rw [adaptive_time, ← (edge_times m).1, paired_time, eq] at a
  dsimp only [EdgeBudgets]
  intro fuel word
  rw [paired_budget, adaptive_budget, eq, a]
  exact ⟨Iff.rfl, Iff.rfl⟩

end HasseCounting.Stack.SampleSweep.Segment
