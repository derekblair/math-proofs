import HasseEdgeNodes
import HasseEdgeClock

/-! The part shared by all successful orders on a two-label core.
Keep the grid charge separate. In particular the width construction
does not require allocating the width, or even a list of 400 sums. -/
namespace HasseCounting.Stack.SampleSweep.Segment
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

private theorem pow2_price (e : ℕ) : Layout.pow2Ticks e + 2 = 5*2^e + 7*e := by
  induction e with
  | zero => simp [Layout.pow2Ticks]
  | succ e ih =>
    unfold Layout.pow2Ticks at ih ⊢
    rw [Finset.sum_range_succ, pow_succ, Layout.dblCost]
    omega

def edgeScaleTicks :=
  12911249390434542948279595860015059371648528964146117564153296782703238138490636161184861578022482340327090801130742717687

set_option exponentiation.threshold 400 in
theorem edge_scale : scaleTicks 2 = edgeScaleTicks := by
  have p (e : ℕ) : Layout.pow2Ticks e = 5*2^e + 7*e - 2 := by
    rw [← pow2_price, Nat.add_sub_cancel]
  simp only [scaleTicks, sampleFactorFlowTicks, degreeFlowTicks, entryFlowTicks,
    p, Layout.powerTicks, ← Minor.sum_range_list]
  decide +kernel

/-- Cleanup, width, sample traffic, root setup and reconstruction.
The pair width W includes the sign bit. -/
def edgeCommon (n : ℕ) :=
  let k := n+60555264
  let S := k*(n+60555267)/2
  let W := Reader.pairWidth 2 n
  cleanCost 2 n + (edgeScaleTicks + finishCost (Reader.scale 2) n +
    sweepCharge (Layout.points 2 n) W k S) +
    (rootCharge 2 n W * k + S) + Lagrange.positiveTicks k W (Points.interpWidth n)

theorem edge_shared (n : ℕ) :
    compactShared 2 n = gridTicks 2 n + edgeCommon n := by
  rw [compactShared_eq]
  simp only [sharedTicks, rootFixed, productionCharge, prepareTicks, edge_scale, sweepTicks,
    rootSetup, reconstructionTicks, Reader.edge_node_count, Reader.edge_node_sum,
    edgeCommon, Nat.add_assoc]

end HasseCounting.Stack.SampleSweep.Segment
