import HasseEdgeRemainder
import HasseEdgePrefixes

/-! An executable version of the remaining polynomial sum. The clock
implication below requires a successful comparison. No evaluation of
the entire residual sum is assumed in the reduction. -/
namespace HasseCounting.Stack
open Minor
set_option maxHeartbeats 1800000

namespace Minor.Tails

theorem packed_total (B : ℕ) :
    totalJobs (fun j => j.packed B) = totalJobs Job.count := by
  simp only [packed_eq, total_blocks]

end Minor.Tails

def edgeBitTest (B : ℕ) :=
  decide (Tails.totalJobs (fun j => j.packed B) = 37278589560845)

theorem edge_bit_test_iff (B : ℕ) :
    edgeBitTest B = true ↔ edgeRemainder = 186901709434827 := by
  rw [edgeBitTest, decide_eq_true_eq, Tails.packed_total, edge_remainder_iff]

namespace SampleSweep.Segment

theorem edge_packed_predictions {B : ℕ} (ok : edgeBitTest B = true) :
    EdgeBudgets 0 edgePaired3 ∧ EdgeBudgets 1 edgePaired4 ∧
    EdgeBudgets 2 edgePaired5 ∧ EdgeBudgets 3 edgePaired6 :=
  edge_absolute_predictions ((edge_bit_test_iff B).mp ok)

end SampleSweep.Segment
end HasseCounting.Stack
