import HasseZeroCover
import HasseAdaptiveClock

/-! The sole trial is the empty tuple. Its three census passes see no
core labels and every increment addresses the first counter. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT Odometer
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

theorem zero_indices (I : Input) (h : (Exec.core I).length = 0) :
    Loop.indices I = [0] := by
  unfold Loop.indices Loop.valid Loop.tuple Loop.rounds
  rw [h] <;> rfl

theorem zero_census (I : Input) (h : (Exec.core I).length = 0) :
    Census.censusTicks I [] = 26*I.n + 24 := by
  have label (j : ℕ) (cs : List ℕ) : Census.labelTicks I [] j cs = 22 := by
    unfold Census.labelTicks Census.digitType
    rw [h] <;> rfl
  have visit (j : ℕ) : Census.visitTicks I [] j + 1 = 23 := by
    rw [Census.visitTicks, label]
  simp only [Census.censusTicks, h, visit, Finset.sum_const, Finset.card_range, smul_eq_mul]
  change 20 + ((2*I.n+2) + ((I.n*23+1) + (I.n+1))) = _
  ring

private theorem orders_zero (I : Input) (h : (Exec.core I).length = 0) (price : ℕ → ℕ) :
    Loop.ordersTicks I price = Cover.coverTicks I + 47 + 27*I.n + price 0 := by
  have empty := List.length_eq_zero_iff.mp h
  have rounds : Loop.rounds I = 1 := by simp [Loop.rounds, h]
  have word : Loop.tuple I 0 = [] := by rw [Loop.tuple, h] <;> rfl
  have start : Loop.frontTicks I = Cover.coverTicks I + 7 := by
    rw [Loop.frontTicks, empty] <;> rfl
  have close : Loop.closeTicks I = 4 := by rw [Loop.closeTicks, empty] <;> rfl
  have trial (a : ℕ) : Loop.passTicks I 0 a = 2 + (26*I.n+24 + (a + (I.n+1+1)) + 2) + 4 := by
    rw [Loop.passTicks, Loop.trialTicks, Loop.bodyTicks, word, zero_census I h, h] <;> rfl
  rw [Loop.ordersTicks, start, close, Loop.loopTicks, rounds, Finset.sum_range_one, trial]
  ring

def zeroOutside (n : ℕ) :=
  (4*n^5 + 5*n^4 + 67*n^3 + 84*n^2 + 274*n + 314) / 2

theorem twice_zero_outside (I : Input) (h : (Exec.core I).length = 0) :
    2 * outsideTicks I =
      4*I.n^5 + 5*I.n^4 + 67*I.n^3 + 84*I.n^2 + 274*I.n + 314 := by
  rw [outsideTicks, orders_zero I h, h, frameTicks, weightTicks]
  simp only [Points.interpWidth, types, Routines.mulCost, Mul.ticks,
    show I.n*I.n+2-1 = I.n*I.n+1 by omega]
  calc
    _ = 2 * Cover.coverTicks I + (4*I.n^5 + 62*I.n^3 + 58*I.n^2 + 236*I.n + 290) := by ring
    _ = _ := by rw [Cover.zero_cover I h]; ring

theorem zero_outside (I : Input) (h : (Exec.core I).length = 0) :
    outsideTicks I = zeroOutside I.n := by
  have := twice_zero_outside I h
  unfold zeroOutside
  omega

end HasseCounting.Stack.SampleSweep.Segment
