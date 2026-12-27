import URMLinkRoot

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker
open Assembly Routing Selector

variable {w h n m j : ℕ}

/-- Register selectors use the clock history, truncated by the
shape of the current prefix. No arithmetic is done on the tag bits. -/
def decodePin (es : Fin m → Bus w) (rs : Fin j → Bus h) (x : Operand w h n m) :
    Output (PinWord n m j) :=
  let e := decodeBank es x.useEdge x.edge
  let r := decodeBank rs x.useReg x.reg
  ⟨⟨x.base,e.value,r.value⟩,e.gates+r.gates⟩

def decodeOp (es : Fin m → Bus w) (rs : Fin j → Bus h) (op : Instruction w h n m) :
    Output (Block n m j) :=
  let x := decodePin es rs op.left
  let y := decodePin es rs op.right
  ⟨⟨op.skip,op.alt,x.value,y.value⟩,x.gates+y.gates⟩

def earlier (rs : Fin (j+1) → Bus h) : Fin j → Bus h :=
  fun i => rs i.castSucc

theorem earlier_indices (h j : ℕ) :
    earlier (Selector.indices h (j+1)) = Selector.indices h j := rfl

def blocks (es : Fin m → Bus w) :
    {r : ℕ} → Records w h n m r → (Fin r → Bus h) → List Bool → Output (List Bool)
  | 0, .empty, _, tail => ⟨tail,0⟩
  | r+1, .push prev op, rs, tail =>
    let z := decodeOp es (earlier rs) op
    let xs := blocks es prev (earlier rs) (List.ofFn ((blockLayout n m r).write z.value) ++ tail)
    ⟨xs.value,xs.gates+z.gates⟩

def serializeBits (es : Fin m → Bus w) (a : Catalog w h n m) :=
  let x := decodePin es a.tags a.ops.out
  let y := blocks es a.ops.records a.tags (List.ofFn ((pinLayout n m a.ops.length).write x.value))
  (⟨y.value,y.gates+x.gates⟩ : Output (List Bool))

theorem blocks_eq (es : Fin m → Bus w) (a : Records w h n m j) (tail : List Bool) :
    blocks es a (Selector.indices h j) tail = Selector.prepend es a tail := by
  induction a generalizing tail with
  | empty => rfl
  | @push r prev op ih =>
    have eq : decodeOp es (Selector.indices h r) op = expandOp es r op := rfl
    simp only [blocks,earlier_indices,eq,ih,Selector.prepend]

theorem serialize_eq (es : Fin m → Bus w) (a : Selector.Image w h n m) :
    serializeBits es (indexed a) = Selector.emit h es a := by
  simp only [serializeBits,indexed,blocks_eq,Selector.emit] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.earlier_indices
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.blocks_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.serialize_eq
