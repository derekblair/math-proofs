import HasseEdgeBankPrice

/-! Only the first level at a given width needs a writer and determinant
calculation. Each later level adds a fixed number of conversion steps. -/
namespace HasseCounting.Stack.SampleSweep.Segment
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

private theorem pairs_succ (m : ℕ) : (m+1).choose 2 = m.choose 2 + m := by
  change (m+1).choose (1+1) = _
  rw [Nat.choose_succ_succ', Nat.choose_one_right, Nat.add_comm]

private theorem accumulated (w m l : ℕ) :
    m*(11*w+25) + levelTicks 2 (w+1) (edgeCells w) l m =
      m * edgeAdvance w + (m*l + m.choose 2) * edgeSlope w + 1 := by
  induction m generalizing l with
  | zero => simp [levelTicks]
  | succ m ih =>
    rw [levelTicks]
    calc
      _ = (bankTicks 6 2 (fun j => emitTicks (w+1) (edgeCells w l m j)) +
            (3 * bankLength 6 2 (w+1) + 2 + 1) + 1 + (11*w+25)) +
          (m*(11*w+25) + levelTicks 2 (w+1) (edgeCells w) (l+1) m) := by ring
      _ = _ := by rw [edge_advance_price, ih, pairs_succ]; ring

/-- The loop exit is already charged to the unit solve. -/
theorem edge_work_total (w m : ℕ) :
    edgeWork w m = m * edgeAdvance w + m.choose 2 * edgeSlope w := by
  have exit : 1 ≤ levelTicks 2 (w+1) (edgeCells w) 0 m := by
    cases m <;> rw [levelTicks]
    omega
  have total := accumulated w m 0
  rw [Nat.mul_zero, Nat.zero_add] at total
  unfold edgeWork
  omega

/-- The first and second differences refer to a fixed word width. -/
theorem edge_work_step (w m : ℕ) :
    edgeWork w (m+1) = edgeWork w m + edgeAdvance w + m * edgeSlope w := by
  rw [edge_work_total, edge_work_total, pairs_succ]
  ring

end HasseCounting.Stack.SampleSweep.Segment
