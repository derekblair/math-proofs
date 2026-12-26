import URMDenseLayout
import URMSelectorCost

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense
open Sequential Assembly Routing KeyBits URMTreewidth

structure Streams (m : ℕ) where
  steps : ℕ
  tape : List Bool
  input : List Bool
  force : Bus m
  permit : Bus m

variable {w h n m : ℕ}

/-- Both parts use the same forward array. The binary instructions
have no selectors, and the dense records have no graph membership
flags or indices. -/
def wire (g : ℕ) (es : List (Bus w)) (xs : List (PairData w n))
    (a : Selector.Image w h n m) : Output (Streams m) :=
  let x := arrange m g es xs
  let z := Selector.emit h x.value.tags a
  ⟨⟨a.length,z.value,x.value.input,x.value.force,x.value.permit⟩,x.gates+z.gates⟩

theorem wire_gates (g : ℕ) (es : List (Bus w)) (xs : List (PairData w n))
    (a : Selector.Image w h n m) :
    (wire g es xs a).gates =
      layoutCost w n m g xs.length es.length + Selector.cost w h m a.length := by
  simp only [wire,arrange_gates,Selector.emit_gates]

variable {V : Type} [LinearOrder V] [Fintype V]

/-- Instantiate the bit inputs from the supplied tree and reference
operands. This definition specifies the encoding, not its cost. -/
def encoded (p : BitField (Sym2 V) w) (t B : ℕ) (td : NiceTD V)
    (a : Input V) (Q D : Finset (Sym2 V)) :=
  let n := Nat.log 2 td.introEdges.card + 1 + B
  let h := Selector.addrWidth td.nodeCount (t+1)
  wire (outside td.introEdges).card ((occurrences td).map p.bits) (inputRows p n a Q D)
    (Selector.image h p (prepare t n td).machine)

def expected (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :
    Streams td.introEdges.card :=
  let E := td.introEdges
  let n := Nat.log 2 E.card + 1 + B
  let f := numbering E
  ⟨(generate t B td f).steps,program t B td f,fullInput n E a,flags f Q,flags f D⟩

theorem encoded_spec (p : BitField (Sym2 V) w) (t B : ℕ) (td : NiceTD V)
    (a : Input V) (Q D : Finset (Sym2 V)) :
    let E := td.introEdges
    let n := Nat.log 2 E.card + 1 + B
    let h := Selector.addrWidth td.nodeCount (t+1)
    let r := (generate t B td (numbering E)).steps
    encoded p t B td a Q D =
      ⟨expected t B td a Q D,
        layoutCost w n E.card (outside E).card (allPairs V).card (occurrences td).length +
        Selector.cost w h E.card r⟩ := by
  intro E n h r
  have sel := Selector.generate_spec t B td (numbering td.introEdges) p
  simp only [encoded,wire,arrange_spec,referenceBank,sel,expected,program_eq]
  <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.wire_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.encoded_spec
