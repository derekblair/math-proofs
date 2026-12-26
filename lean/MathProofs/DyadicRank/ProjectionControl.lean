import MathProofs.DyadicRank.ProjectionFrames
import MathProofs.DyadicRank.StackProgram

/-! Counting the generator's branches requires the shape of the
projection plan. Arbitrary plans can have many empty sequences and
no frames at all. -/
namespace DyadicRank.BufferStack

theorem visits_copies (p : Plan) (k : ℕ) :
    visits (copies p k) = 1+k*(visits p+1) := by
  induction k with
  | zero => simp [copies,visits]
  | succ k ih => rw [copies,visits,ih,Nat.succ_mul]; omega

end DyadicRank.BufferStack

namespace DyadicRank.Shared
open BufferStack

theorem tensor_visits (j : ℕ) : visits (tensorPlan j)+2 ≤ 3*steps (tensorPlan j) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [tensorPlan,visits,visits_copies,steps_frame,steps_copies]
    omega

theorem crop_visits (d : ℕ) : visits (cropPlan d)+2 ≤ 3*steps (cropPlan d) := by
  rw [cropPlan,visits,steps_frame]
  have := tensor_visits (Nat.clog 4 d)
  omega

theorem inverse_visits (m : ℕ) : visits (inversePlan m)+2 ≤ 3*steps (inversePlan m) := by
  induction m with
  | zero => decide
  | succ m ih =>
    simp only [inversePlan,visits,visits_copies,steps_frame,steps_seq,steps_copies]
    have := crop_visits (2^(m+1))
    omega

theorem projection_visits (x s : ℕ) :
    visits (projectionPlan x s)+2 ≤ 3*steps (projectionPlan x s) := by
  dsimp only [projectionPlan]
  rw [visits,visits,visits_copies,steps_frame,steps_seq,steps_copies]
  have hi := inverse_visits (Nat.clog 2 s)
  have hc := Nat.mul_le_mul_left (triples x s) (crop_visits s)
  linarith only [hi,hc,Nat.zero_le (triples x s)]

end DyadicRank.Shared
