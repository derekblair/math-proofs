import URMLinkTags
import URMDensePrepare

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker
open Assembly Sequential Dense URMTreewidth

variable {k t h n m : ℕ}

/-- From the two arrays and the assembled catalog to the two bit
lists and masks. Both selector banks now come from previous stages. -/
def layoutWith (g : ℕ) (pairs : List (Bus (k+1) × Bus (k+1)))
    (rows : List (PairData ((k+1)+(k+1)) n)) (a : Catalog ((k+1)+(k+1)) h n m) :
    Output (Streams m) :=
  let es := orientList k pairs
  let x := arrange m g es.value rows
  let z := serializeBits x.value.tags a
  ⟨⟨a.ops.length,z.value,x.value.input,x.value.force,x.value.permit⟩,es.gates+(x.gates+z.gates)⟩

theorem layout_eq (g : ℕ) (pairs : List (Bus (k+1) × Bus (k+1)))
    (rows : List (PairData ((k+1)+(k+1)) n)) (a : Selector.Image ((k+1)+(k+1)) h n m) :
    layoutWith g pairs rows (indexed a) = prepareBits g pairs rows a := by
  simp only [layoutWith,serialize_eq,prepareBits,wire] <;> rfl

def linkBits (t h g : ℕ) (pairs : List (Bus (k+1) × Bus (k+1)))
    (rows : List (PairData ((k+1)+(k+1)) n)) (data : Script (t+1) ((k+1)+(k+1)) n m) :
    Output (Streams m) :=
  let a := produce t h data
  let z := layoutWith g pairs rows a.value
  ⟨z.value,a.gates+z.gates⟩

variable {V : Type} [LinearOrder V] [Fintype V]

def linked (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :=
  let p := edgeCode V
  let n := Nat.log 2 td.introEdges.card + 1 + B
  linkBits t (Selector.addrWidth td.nodeCount (t+1)) (outside td.introEdges).card
    ((endpoints td).map twoWords) (inputRows p n a Q D)
    (script p n td.introEdges.card td (fun _ => (0 : Fin (t+1))))

def extraGates (t n : ℕ) (td : NiceTD V) :=
  linkCost (Selector.addrWidth td.nodeCount (t+1)) (prepare t n td).machine.length

theorem linked_spec (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :
    let n := Nat.log 2 td.introEdges.card + 1 + B
    let y := fromTree t B td a Q D
    linked t B td a Q D =
      ⟨y.value,extraGates t n td + (KeyBits.Canon.keyBuild t td + KeyBits.keyGates t n td)
        + y.gates⟩ := by
  simp only [linked,linkBits,produce_spec,layout_eq,extraGates,fromTree]

theorem linked_value (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :
    (linked t B td a Q D).value = Dense.expected t B td a Q D := by
  simp only [linked_spec,Dense.streams_eq]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.layout_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.linked_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.linked_value
