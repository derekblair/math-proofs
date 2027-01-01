import URMMillFinite

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
open Forest.Stream.Returns (Head putBit getBit)

theorem logic_entries (b h l x z : Bool) :
    (fragments (logic b h l x z)).length = 14 := by
  simp only [logic,adder,fragments,List.length_cons,List.length_nil] <;> rfl

def entries : Phase → ℕ
  | .load => 6
  | .seed => 8
  | .back => 22
  | .pick | .clear => 4
  | .row .. => 88
  | .halt => 1

theorem entries_eq (p : Phase) : (fragments (code p)).length = entries p := by
  cases p <;>
    simp only [code,fragments,List.length_cons,List.length_nil,List.length_append,
      logic_entries,entries] <;> rfl

/-- Counts all stop branches and repeated exits. This is a bound on
the number of command values, independent of the current tape data. -/
theorem catalog_size : catalog.length = 749 := by
  simp only [catalog,phases,List.flatMap_cons,List.flatMap_nil,List.length_append,
    List.length_nil,entries_eq,entries] <;> rfl

theorem controller_bound :
    ∃ cs : List Code, cs.length = 749 ∧
      ∀ (s : State) (j : ℕ), command (after j (.dispatch s)).1 ∈ cs :=
  ⟨catalog,catalog_size,finite_control⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.logic_entries
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.entries_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.catalog_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.controller_bound
