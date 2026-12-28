import URMHeadProgram

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
open Routing

/-- Release a known extent. One pop and one movement per bit,
with no inspection of the underlying suffix. -/
def release : ℕ → List Bool → ℕ → List Bool × ℕ
  | 0, s, p => (s,p)
  | k+1, s, p => release k s.tail (p+2)

theorem release_prefix (xs s : List Bool) (p : ℕ) :
    release xs.length (xs ++ s) p = (s,p+2*xs.length) := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons,List.cons_append,release,List.tail_cons,ih]
    congr 1 <;> omega

theorem release_all {d : ℕ} {xs : List Bool} (len : xs.length = d) :
    release d xs 0 = ([],2*d) := by
  simpa only [List.append_nil,zero_add,len] using release_prefix xs [] 0

theorem stack_extent (n m r : ℕ) (t b : List Bool) :
    let u := executeList n m b t r
    u.stack.length = r*cellBits n m ∧ u.writes = r*cellBits n m := by
  induction r with
  | zero => simp [executeList]
  | succ j ih =>
    obtain ⟨size,writes⟩ := ih
    simp [executeList,advance,emit_spec,List.length_append,record_length,
      size,writes,Nat.succ_mul,add_comm]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.release_prefix
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.release_all
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.stack_extent
