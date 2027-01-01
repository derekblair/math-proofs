import URMPostorderStack

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.Pending

open URMTreewidth
variable {p t : ℕ}

/-- Every transition up to and including the final leaf writes one socket. -/
theorem exact_prefix (n : ℕ) (u : State p t) (h : n ≤ remaining u.1) :
    (pump n u).2.length = u.2.length + n := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    have one : (step u).2.length = u.2.length + 1 := by
      rcases u with ⟨_|⟨⟨td,r⟩,js⟩,xs⟩
      · exact (Nat.not_succ_le_zero _ h).elim
      cases td with
      | join a b => rw [step]; split <;> rfl
      | _ => rfl
    have balance := conserved u
    rw [pump,ih (step u) (by omega),one]
    omega

/-- A tie fills the peak on the first descent. A strict inequality
fills it after the smaller subtree has been completely discharged. -/
theorem reach (td : NiceTD (BitVec p)) (s : Slots p t) (js : Jobs p t) (xs : Tape p t) :
    ∃ n < td.nodeCount, (pump n ((td,s)::js,xs)).1.length = height td + 1 + js.length := by
  induction td generalizing s js xs with
  | leaf => exact ⟨0,Nat.zero_lt_one,by simp [pump,height,Nat.add_comm]⟩
  | introV v c ih =>
    obtain ⟨n,lt,eq⟩ := ih (clear s v) js (.fixed (.inr (.inl (index s v))) :: xs)
    exact ⟨n+1,Nat.succ_lt_succ lt,eq⟩
  | forgetV v c ih =>
    obtain ⟨n,lt,eq⟩ := ih (place s v) js (.fixed (.inr (.inr (.inl (gap s)))) :: xs)
    exact ⟨n+1,Nat.succ_lt_succ lt,eq⟩
  | introE u v c ih =>
    obtain ⟨n,lt,eq⟩ := ih s js (.edge (index s u) (index s v) s(u,v) :: xs)
    exact ⟨n+1,Nat.succ_lt_succ lt,eq⟩
  | join l r hl hr =>
    simp only [NiceTD.nodeCount,height]
    by_cases le : height r ≤ height l
    · let tail : Tape p t := .fixed (.inr (.inr (.inr (.inr false)))) :: xs
      by_cases same : height l = height r
      · obtain ⟨n,lt,eq⟩ := hr s ((l,s)::js) tail
        refine ⟨n+1,by omega,?_⟩
        rw [pump,step,ite_eq_left le,ite_eq_left same,eq,List.length_cons]
        omega
      · obtain ⟨n,lt,eq⟩ := hl s js (walk r s tail)
        refine ⟨r.nodeCount+n+1,by omega,?_⟩
        rw [pump,step,ite_eq_left le,pump_add,pump_walk,ite_eq_right same,max_eq_left le]
        exact eq
    · have ne : height l ≠ height r := by omega
      let tail : Tape p t := .fixed (.inr (.inr (.inr (.inr true)))) :: xs
      obtain ⟨n,lt,eq⟩ := hr s js (walk l s tail)
      refine ⟨l.nodeCount+n+1,by omega,?_⟩
      rw [pump,step,ite_eq_right le,pump_add,pump_walk,ite_eq_right ne,
        max_eq_right (le_of_not_ge le)]
      exact eq

theorem stack_peak (td : NiceTD (BitVec p)) (t : ℕ) :
    (∀ n, (pump n (beginWith td t)).1.length ≤ height td + 1) ∧
    ∃ n < td.nodeCount, (pump n (beginWith td t)).1.length = height td + 1 := by
  refine ⟨fun n => (prefix_state td t n).1.length,?_⟩
  simpa only [beginWith,List.length_nil,add_zero] using reach td (blank p t) [] []

/-- The top tree, unlike the saved siblings, is parsed on every visit.
Count its nodes even when the same subtree was already read at an ancestor. -/
def leading : Jobs p t → ℕ
  | [] => 0
  | (td,_)::_ => td.nodeCount

def rereads (td : NiceTD (BitVec p)) (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => rereads td t n + leading (pump n (beginWith td t)).1

theorem leading_le (td : NiceTD (BitVec p)) (t n : ℕ) (hn : n ≤ td.nodeCount) :
    leading (pump n (beginWith td t)).1 + n ≤ td.nodeCount := by
  have small (js : Jobs p t) : leading js ≤ remaining js := by
    rcases js with _|⟨⟨u,r⟩,tail⟩
    · exact le_rfl
    · exact Nat.le_add_right _ _
  have emit : (pump n (beginWith td t)).2.length = n := by
    simpa only [beginWith,List.length_nil,zero_add] using
      exact_prefix n (beginWith td t) (by simpa [beginWith,remaining] using hn)
  have balance := (prefix_state td t n).2
  rw [emit] at balance
  exact (Nat.add_le_add_right (small _) n).trans balance.le

theorem rereads_prefix (td : NiceTD (BitVec p)) (t n : ℕ) (hn : n ≤ td.nodeCount) :
    2 * rereads td t n + n*n ≤ n * (2 * td.nodeCount + 1) := by
  induction n with
  | zero => simp [rereads]
  | succ n ih =>
    have pre : n ≤ td.nodeCount := by omega
    rw [rereads]
    nlinarith [ih pre,leading_le td t n pre]

theorem rereads_le (td : NiceTD (BitVec p)) (t : ℕ) :
    2 * rereads td t td.nodeCount ≤ td.nodeCount * (td.nodeCount + 1) := by
  nlinarith [rereads_prefix td t td.nodeCount le_rfl]

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.Pending

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.Pending.exact_prefix
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.Pending.reach
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.Pending.stack_peak
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.Pending.leading_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.Pending.rereads_prefix
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.Pending.rereads_le
