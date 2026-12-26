import URMCanonPins

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon
variable {b n m : ℕ}

/-- Decode each incidence and live comparison once. Parallel outputs
can feed every subsequent trial without additional gates. -/
def expandPins (p : Pins b n m) : Output (Numbered b n m) :=
  let s : Numbered b n m :=
    ⟨fun i => p.1 i 0,fun i => p.2.1 i 0,fun i v => (incident p i v).value,
      fun i => p.2.2.2.1 i 0,fun i j => (ordered p i j).value⟩
  ⟨s,(∑ i, ∑ v, (incident p i v).gates) + (∑ i, ∑ j, (ordered p i j).gates)⟩

def readPrice (b n m : ℕ) :=
  let w := fieldWidth b n m
  m*((b+n)*(4*w+2)) + (b+m)*((b+m)*(6*w+2))

theorem expand_gates (p : Pins b n m) : (expandPins p).gates = readPrice b n m := by
  simp only [expandPins,incident_gates,ordered_gates,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Nat.cast_id,Vertex,Token,Fintype.card_sum,Fintype.card_fin,readPrice]

theorem expand_value (x : Row b n m) :
    (expandPins (pins x)).value = Summary.Bits.decode x := by
  obtain ⟨a,d,p,s,r⟩ := x
  simp only [expandPins,incident_value,ordered_value] <;> rfl

def readRow (b n m : ℕ) (z : Bus (rowWidth b n m)) :=
  expandPins ((layout b n m).parse z)

theorem readRow_spec (x : Row b n m) :
    readRow b n m ((rowField b n m).bits x) =
      ⟨Summary.Bits.decode x,readPrice b n m⟩ := by
  rw [readRow,parse_row,← expand_value x,← expand_gates (pins x)]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.expand_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.expand_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.readRow_spec
