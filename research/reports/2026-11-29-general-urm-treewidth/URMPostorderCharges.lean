import URMPostorderCold

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
open URMTreewidth
variable {s : Source} {G : SimpleGraph (BitVec s.p)} {a : Input (BitVec s.p)}

def Reading.total (r : Reading) := r.trials + r.visits + r.gates + r.traffic + r.peak

theorem resident_le (b d w : ℕ) : resident b d w ≤ envelope b d w :=
  le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_left _ _) (resources_le b d w))

theorem answerBits_le (b d w : ℕ) : payloadBits b d w + 1 ≤ envelope b d w := by
  have one : 1 ≤ states b := by unfold states; exact Nat.succ_le_of_lt (by positivity)
  have h : payloadBits b d w + 1 ≤ rowBits b d w := by unfold payloadBits rowBits; omega
  have frame : rowBits b d w ≤ Frame b d w := le_mul_of_one_le_left (Nat.zero_le _) one
  have stack : Frame b d w ≤ (Nat.log 2 d + 1) * Frame b d w :=
    le_mul_of_one_le_left (Nat.zero_le _) (by omega)
  refine (h.trans (frame.trans stack)).trans (le_trans ?_ (resources_le b d w))
  unfold spaceBound workSpace
  omega

theorem routing_le (h : Admissible s G a) :
    (assemble s).routing ≤
      12 * envelope (s.t+1) s.td.nodeCount s.w + 64 * (sourceBits s).length^3 := by
  rw [routing_eq h,routingFee]
  have m := (references_exact a h.valid.1).2.1.ge.trans
    ((references_le _).trans (sockets_length _ _).le)
  have small := source_lower s
  apply Nat.add_le_add
  · rw [mul_left_comm]
    refine Nat.mul_le_mul_left _ (le_trans ?_ (resident_le _ _ _))
    exact le_trans (Nat.mul_le_mul m (show kinds (s.t+1) ≤ cmdBits (s.t+1) s.w by
      unfold cmdBits; omega)) (Nat.le_add_left _ _)
  · let i := (sourceBits s).length
    have hm : s.td.introEdges.card ≤ i := by unfold i; omega
    have hn : s.rows.length ≤ i := by unfold i; omega
    have hf : routeFee s.p s.w ≤ 64*i := by unfold routeFee i; omega
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul hm hn) hf) (by change i*i*(64*i) ≤ 64*i^3; ring_nf; exact le_rfl)

theorem receipt_total (h : Admissible s G a) :
    let i := (sourceBits s).length
    let e := envelope (s.t+1) s.td.nodeCount s.w
    (receipt i (assemble s) (ideal s a)).total ≤ 35*e + 132*i^3 := by
  intro i e
  obtain ⟨size,trial,visits⟩ := assemble_shape s
  have trial' : (assemble s).trials ≤ e := trial.trans (factoryLimit_le _ _ _)
  have route' : (assemble s).routing ≤ 12*e + 64*i^3 := routing_le h
  have reply := answerBits_le (s.t+1) s.td.nodeCount s.w
  have budget := (ideal_spec h).2.2
  have small : s.td.nodeCount ≤ i := le_trans (by omega) (source_lower s)
  have cube : i ≤ i^3 := by
    have pos : 0 < i := lt_of_lt_of_le (by omega) (source_lower s)
    exact (pow_one i).symm.le.trans (Nat.pow_le_pow_right pos (by decide))
  simp only [Reading.total,receipt,Codec.fixed,size,visits]
  unfold e at *
  omega

/-- One numerical bound on heterogeneous counters. It does not give
a bit implementation for each trial or node visit. -/
def coldBound (t n : ℕ) := 167 * (2^((attemptBits (t+1)+4)*40) * n^40)

theorem coldBound_le (h : Admissible s G a) :
    (receipt (sourceBits s).length (assemble s) (ideal s a)).total ≤
      coldBound s.t (sourceBits s).length := by
  let n := (sourceBits s).length
  let c := 2^((attemptBits (s.t+1)+4)*40)
  have low := source_lower s
  have pos : 0 < n := by unfold n; omega
  have room : s.td.nodeCount + s.w + 2 ≤ n := by unfold n; omega
  have env : envelope (s.t+1) s.td.nodeCount s.w ≤ c*n^40 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left room _)
  have cube : n^3 ≤ c*n^40 := (Nat.pow_le_pow_right pos (by decide : 3 ≤ 40)).trans
    (le_mul_of_one_le_left (Nat.zero_le _) (Nat.succ_le_of_lt (by unfold c; positivity)))
  exact (receipt_total h).trans ((Nat.add_le_add (Nat.mul_le_mul_left 35 env)
    (Nat.mul_le_mul_left 132 cube)).trans (by rw [← add_mul]; exact le_rfl))

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.resident_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.answerBits_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.routing_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.receipt_total
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.coldBound_le
