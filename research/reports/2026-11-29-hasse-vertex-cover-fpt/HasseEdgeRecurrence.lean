import HasseEdgeRoute
import HasseEdgeSurcharge
import HasseEdgeController
import HasseEdgeReduction

/-! The point affects the root time only through the sign of a single
ordinary determinant. This identity is independent of grid retention. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open CoMoMRecursiveEvaluator
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

/-- Subtract the one loop exit already included in the unit finish.
Preparing and releasing the level counters adds 11w+25 per level. -/
def edgeWork (w m : ℕ) :=
  m*(11*w+25) + (levelTicks 2 (w+1) (edgeCells w) 0 m - 1)

def edgeUnsigned (m : ℕ) :=
  unitRoot 2 (m+3) [1,1,1,0,0,0,0,0,0,0,0] + edgeWork (Reader.pairWidth 2 (m+3) - 1) m

private theorem finish_price (w m t : ℕ) :
    Clock.arithmeticFinish w 2 t m (fun _ : Fin 6 => 1) (fun _ : Alphabet 2 => 1) =
      Clock.unitFinish 2 w 2 (fun _ : Fin 6 => 1) + edgeWork w m +
        (if edgeDet t < 0 then m*384*(w+2) else 0) := by
  have exit : 1 ≤ levelTicks 2 (w+1) (edgeCells w) 0 m := by
    cases m <;> rw [levelTicks]
    omega
  rw [Clock.arithmeticFinish, edge_level_price, Clock.unitFinish, edgeWork]
  unfold prepareLevelTicks countLevelTicks releaseTicks
  rw [Nat.mul_add m (11*w) 24, Nat.mul_add m (11*w) 25]
  omega

private theorem repeated_price (m t : ℕ) :
    arithmeticRoot 2 (m+3) t [1,1,m+1,0,0,0,0,0,0,0,0] =
      edgeUnsigned m + (if edgeDet t < 0 then edgeExtra m else 0) := by
  have positive : 1 ≤ Reader.pairWidth 2 (m+3) :=
    (Points.interpWidth_pos _).trans (Reader.width_output _ _)
  have extra : m*384*(Reader.pairWidth 2 (m+3) - 1 + 2) = edgeExtra m := by
    rw [show Reader.pairWidth 2 (m+3) - 1 + 2 = Reader.pairWidth 2 (m+3) + 1 by omega,
      edgeExtra]
    ring
  have eq := edge_arithmetic_root m (m+3) t
  dsimp only at eq
  rw [finish_price, extra] at eq
  unfold edgeUnsigned
  omega

/-- No price hypothesis, tail condition or sample interval is needed.
For m = 0 both the extra levels and the sign correction vanish. -/
theorem edge_root_price (m t : ℕ) :
    edgeRoot m t = edgeUnsigned m + (if edgeDet t < 0 then edgeExtra m else 0) := by
  simp only [edgeRoot, edge_population]
  by_cases test : ([1,1,m+1,0,0,0,0,0,0,0,0] : List ℕ).all (fun x => decide (x ≤ 1)) = true
  · rw [ite_eq_left test]
    have small : ∀ x ∈ ([1,1,m+1,0,0,0,0,0,0,0,0] : List ℕ), x ≤ 1 := by
      simpa using test
    have := small (m+1) (by simp)
    have hm : m = 0 := by omega
    subst m
    simp [edgeUnsigned, edgeWork, levelTicks, edgeExtra]
  · rw [ite_eq_right test]
    exact repeated_price m t

end HasseCounting.Stack.SampleSweep.Segment
