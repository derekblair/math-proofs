import URMTableCost

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape

/-- Transfer one bit at a time. The second component counts nonempty
steps. There is a final test for an empty source on each invocation. -/
def shiftBits : List Bool → List Bool → ℕ → List Bool × ℕ
  | [], dst, n => (dst,n)
  | x::xs, dst, n => shiftBits xs (x::dst) (n+1)

theorem shiftBits_eq (xs dst : List Bool) (n : ℕ) :
    shiftBits xs dst n = (xs.reverse ++ dst,n+xs.length) := by
  induction xs generalizing dst n with
  | nil => rfl
  | cons x xs ih =>
    rw [shiftBits,ih,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    congr 1 <;> omega

/-- Save the current marked record on a separate bit stack. The
reader has already charged its fetch. Each shifted bit costs a write. -/
def saveRecord (held : Tally (List Bool)) (bits : List Bool) (g reads tests : ℕ) :
    Tally (List Bool) :=
  let r := shiftBits bits held.value 0
  ⟨r.1,held.gates+g,held.traffic+reads+r.2,held.control+tests+r.2+1⟩

/-- Pop the whole prefix onto the unconsumed part of the table.
For each bit this time charge both a read and a write. -/
def putBack (held out : Tally (List Bool)) : Tally (List Bool) :=
  let r := shiftBits held.value out.value 0
  ⟨r.1,held.gates+out.gates,held.traffic+out.traffic+2*r.2,held.control+out.control+r.2+1⟩

/-- Concatenation appears only in the invariant. The older stack
contributes no extra final test when both stacks pop together. -/
def under (older held : Tally (List Bool)) : Tally (List Bool) :=
  ⟨held.value ++ older.value,older.gates+held.gates,
    older.traffic+held.traffic,older.control+held.control⟩

def prependSaved (older out : Tally (List Bool)) : Tally (List Bool) :=
  ⟨older.value.reverse ++ out.value,older.gates+out.gates,
    older.traffic+out.traffic+2*older.value.length,older.control+out.control+older.value.length⟩

theorem save_under (older held : Tally (List Bool)) (bits : List Bool) (g reads tests : ℕ) :
    saveRecord (under older held) bits g reads tests =
      under older (saveRecord held bits g reads tests) := by
  simp only [saveRecord,under,shiftBits_eq,List.append_assoc,Nat.add_assoc]

theorem pop_under (older held out : Tally (List Bool)) :
    putBack (under older held) out = prependSaved older (putBack held out) := by
  simp only [putBack,under,prependSaved,shiftBits_eq,List.reverse_append,List.append_assoc,
    List.length_append]
  congr 1 <;> omega

theorem save_space (held : Tally (List Bool)) (bits rest : List Bool) (g reads tests : ℕ) :
    (saveRecord held bits g reads tests).value.length + rest.length =
      held.value.length + (bits ++ rest).length := by
  simp only [saveRecord,shiftBits_eq,List.length_append,List.length_reverse]
  omega

theorem pop_space (held out : Tally (List Bool)) :
    (putBack held out).value.length = held.value.length + out.value.length := by
  simp only [putBack,shiftBits_eq,List.length_append,List.length_reverse]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.shiftBits_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.save_under
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.pop_under
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.save_space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.pop_space
