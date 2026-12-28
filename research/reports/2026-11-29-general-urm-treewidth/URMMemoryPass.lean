import URMMemoryScan

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory
/-- Price delivery at ordered ports. The instruction string is
supplied. Reverse the answers into chronological order before
charging for delivery of memory and answers. -/
def run (xs code : List Bool) : State :=
  let u := execute code ⟨xs,[],[],2*xs.length+2*code.length⟩
  let t := HeadTape.restore u.answers [] u.work
  ⟨u.memory,u.saved,t.1,t.2+2*u.memory.length+2*t.1.length⟩

variable {xs dst out : List Bool} {ops : List Access}

theorem run_eq (h : Trace xs ops dst out) :
    run xs (encodeOps ops) =
      ⟨dst,[],out,15*distance ops+31*ops.length+4*xs.length+2⟩ := by
  obtain ⟨hm,ho⟩ := extent h
  simp only [run,execute_eq h,List.append_nil,HeadTape.restore_eq,
    List.reverse_reverse,List.length_reverse,encoded_length,hm,ho]
  congr 1 <;> omega

theorem run_bound (h : Trace xs ops dst out) {u : ℕ}
    (space : xs.length ≤ u) (count : ops.length ≤ u) (pos : 1 ≤ u) :
    (run xs (encodeOps ops)).work ≤ 52*(u*u) := by
  have a := (travel h).trans (Nat.mul_le_mul space count)
  have b : u ≤ u*u := le_mul_of_one_le_right (Nat.zero_le _) pos
  rw [run_eq h]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.run_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.run_bound
