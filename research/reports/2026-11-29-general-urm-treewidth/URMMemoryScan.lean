import URMMemoryTrace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory
structure State where
  memory : List Bool
  saved : List Bool
  answers : List Bool
  work : ℕ

/-- A true bit moves one cell. A false bit introduces mode and
data. Both modes push the old value and write through a switch.
The prefix is returned to the memory before the next command. -/
def execute : List Bool → State → State
  | true::ops, ⟨b::xs,s,y,p⟩ => execute ops ⟨xs,b::s,y,p+8⟩
  | false::w::v::ops, ⟨b::xs,s,y,p⟩ =>
    let z := HeadTape.restore s (HeadTape.muxBit w v b::xs) (p+17)
    execute ops ⟨z.1,[],b::y,z.2⟩
  | _, u => { u with work := u.work+1 }

theorem seek (l xs s y ops : List Bool) (p : ℕ) :
    execute (List.replicate l.length true ++ ops) ⟨l ++ xs,s,y,p⟩ =
      execute ops ⟨xs,l.reverse ++ s,y,p+8*l.length⟩ := by
  induction l generalizing s p with
  | nil => simp
  | cons b l ih =>
    simp only [List.length_cons,List.replicate_succ,List.cons_append,execute,ih,
      List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [show p+8+8*l.length = p+8*(l.length+1) by omega]

theorem one (l : List Bool) (b : Bool) (r : List Bool) (a : Access)
    (ops y : List Bool) (p : ℕ) (addr : a.addr = l.length) :
    execute (List.replicate a.addr true ++ false::a.store::a.value::ops)
      ⟨l ++ b::r,[],y,p⟩ =
      execute ops ⟨l ++ replaceBit a b::r,[],b::y,p+13*a.addr+18⟩ := by
  rw [addr,seek]
  simp only [List.append_nil,execute,HeadTape.restore_eq,HeadTape.muxBit_eq,
    List.reverse_reverse,List.length_reverse,replaceBit]
  rw [show p+8*l.length+17+5*l.length+1 = p+13*l.length+18 by omega]

/-- The answer stack has the last answer on top. The earlier
contents of that stack survive, and the return stack is empty. -/
theorem execute_eq {xs dst out : List Bool} {ops : List Access}
    (h : Trace xs ops dst out) (y : List Bool) (p : ℕ) :
    execute (encodeOps ops) ⟨xs,[],y,p⟩ =
      ⟨dst,[],out.reverse ++ y,p+13*distance ops+18*ops.length+1⟩ := by
  induction h generalizing y p with
  | done => simp [execute,encodeOps,distance]
  | @step l b r a ops dst out addr next ih =>
    rw [encodeOps,one l b r a _ _ _ addr,ih]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,
      distance,List.length_cons]
    congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.seek
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.one
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.execute_eq
