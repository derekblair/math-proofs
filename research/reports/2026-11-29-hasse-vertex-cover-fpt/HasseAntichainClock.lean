import HasseZeroSolver
import HasseZeroGridCost
import HasseZeroOutside

/-! Eliminate every remaining grid and census operation. The two times
now use only arithmetic on the label count, including for n = 0. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

theorem zero_scale : scaleTicks 0 = 333893 := by
  simp only [scaleTicks, sampleFactorFlowTicks, degreeFlowTicks, entryFlowTicks,
    Layout.pow2Ticks, Layout.powerTicks, ← Minor.sum_range_list] <;> decide

def antichainInterpolation (n : ℕ) :=
  let G := n+49
  let W := 8*(66283*(n+1))^3
  let S := G*(G+1)/2
  (4*n^3 + 688*n^2 + 39572*n + 758147) +
    (G*zeroBase W n + (9*W+15)*S) +
    (n+60 + (333893 + finishCost 66283 n + sweepCharge G W G S) +
      Lagrange.positiveTicks G W (n*n+2))

theorem antichain_interpolation (n : ℕ) :
    zeroInterpolation n = antichainInterpolation n := by
  have clean : cleanCost 0 n = n+60 := by
    change 1*(2*1+(n+49+1))+1 + 2 + 0 + 2*(0*2*(1*(2*1+(n+49+1))+1)) + 5 = _
    ring
  dsimp only [zeroInterpolation]
  rw [zero_grid, clean, prepareTicks, zero_scale] <;> rfl

def antichainPaired (n : ℕ) := zeroOutside n + antichainInterpolation n

def antichainAdaptive (n : ℕ) := zeroOutside n + shortcutCost n

theorem zero_clocks (I : Input) (h : (Exec.core I).length = 0) :
    pairedTicks I = antichainPaired I.n ∧ adaptiveTicks I = antichainAdaptive I.n := by
  have neg : ¬ 0 < (Exec.core I).length := by omega
  have skip : ¬ (0 < (Exec.core I).length ∧ (Exec.core I).length < I.n) :=
    fun a => neg a.1
  constructor
  · rw [pairedTicks, zero_outside I h, zero_indices I h, List.map_singleton, List.sum_singleton,
      interpolationTicks, ite_eq_right neg, zero_interpolation I h, antichain_interpolation] <;> rfl
  · rw [adaptiveTicks, ite_eq_right skip, zero_outside I h, zero_indices I h, List.map_singleton,
      List.sum_singleton, bypassTicks, ite_eq_left h] <;> rfl

/-- Both cutoffs include the initial and final TM2 protocol. -/
def AntichainBudgets (I : Input) (p a : ℕ) : Prop :=
  ∀ (fuel : ℕ) (word : List Bool),
    (Nonempty (Turing.TM2OutputsInTime pairedMachine.tm (encodeInput I) (some word) fuel) ↔
      p ≤ fuel ∧ word = encodeCount I.n.factorial) ∧
    (Nonempty (Turing.TM2OutputsInTime adaptiveMachine.tm (encodeInput I) (some word) fuel) ↔
      a ≤ fuel ∧ word = encodeCount I.n.factorial)

theorem antichain_budgets (I : Input) (h : (Exec.core I).length = 0) :
    AntichainBudgets I (antichainPaired I.n) (antichainAdaptive I.n) := by
  obtain ⟨p, a⟩ := zero_clocks I h
  intro fuel word
  rw [paired_budget, adaptive_budget, p, a, emptyCore_count I h]
  exact ⟨Iff.rfl, Iff.rfl⟩

end HasseCounting.Stack.SampleSweep.Segment
