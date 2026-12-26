import URMSelectorPins

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Selector
open Assembly Routing KeyBits

/-- The shape of the input fixes just the number of instructions.
Each record contains two op bits and two complete binary operands. -/
inductive Records (w h n m : ℕ) : ℕ → Type where
  | empty : Records w h n m 0
  | push {j : ℕ} (prev : Records w h n m j) (op : Instruction w h n m) :
      Records w h n m (j+1)

structure Image (w h n m : ℕ) where
  length : ℕ
  records : Records w h n m length
  out : Operand w h n m

variable {V : Type} {w h n m r : ℕ}

def records (h : ℕ) (p : BitField (Sym2 V) w) :
    {j : ℕ} → Code V n m j → Records w h n m j
  | _, .empty => .empty
  | _, .push prev op => .push (records h p prev) (instruction h p op)

def image (h : ℕ) (p : BitField (Sym2 V) w) (c : Machine V n m) : Image w h n m :=
  ⟨c.length,records h p c.code,operand h p c.pin⟩

/-- Start at the newest instruction with the output as its suffix.
The array of edge codes is shared by every instruction. -/
def prepend (es : Fin m → Bus w) :
    {j : ℕ} → Records w h n m j → List Bool → Output (List Bool)
  | 0, .empty, tail => ⟨tail,0⟩
  | j+1, .push prev op, tail =>
    let block := expandOp es j op
    let xs := prepend es prev (List.ofFn ((blockLayout n m j).write block.value) ++ tail)
    ⟨xs.value,xs.gates+block.gates⟩

def emit (h : ℕ) (es : Fin m → Bus w) (a : Image w h n m) : Output (List Bool) :=
  let x := expandPin es a.length a.out
  let y := prepend es a.records (List.ofFn ((pinLayout n m a.length).write x.value))
  ⟨y.value,y.gates+x.gates⟩

def cost (w h m r : ℕ) := (2*r+1)*m*(2*w+2) + r*r*(2*h+2)

theorem prepend_gates (es : Fin m → Bus w) (a : Records w h n m r) (tail : List Bool) :
    (prepend es a tail).gates + pinCost w h m r = cost w h m r := by
  induction a generalizing tail with
  | empty => simp [prepend,pinCost,cost]
  | @push j prev op ih =>
    have step (x : ℕ) : x + 2*pinCost w h m j + pinCost w h m (j+1) =
        (x + pinCost w h m j) + pinCost w h m j + pinCost w h m (j+1) := by ring
    simp only [prepend,expandOp_gates,step,ih]
    unfold pinCost cost
    ring

theorem emit_gates (h : ℕ) (es : Fin m → Bus w) (a : Image w h n m) :
    (emit h es a).gates = cost w h m a.length := by
  simp only [emit,expandPin_gates,prepend_gates]

variable [DecidableEq V]

theorem prepend_value (h : ℕ) (p : BitField (Sym2 V) w) (es : Fin m → Sym2 V)
    (c : Code V n m r) (fit : r ≤ 2^h) (tail : List Bool) :
    (prepend (fun i => p.bits (es i)) (records h p c) tail).value =
      prependCode es c tail := by
  revert fit tail
  induction c with
  | empty => intro fit tail; rfl
  | @push j prev op ih =>
    intro fit tail
    have small : j ≤ 2^h := (Nat.le_succ j).trans fit
    simp only [records,prepend,expandOp_value p es op small,prependCode,ih small]

theorem emit_spec (h : ℕ) (p : BitField (Sym2 V) w) (es : Fin m → Sym2 V)
    (c : Machine V n m) (fit : c.length ≤ 2^h) :
    emit h (fun i => p.bits (es i)) (image h p c) =
      ⟨serialize es c,cost w h m c.length⟩ := by
  simp only [emit,image,expandPin_value p es c.pin fit,prepend_value h p es c.code fit,
    expandPin_gates,prepend_gates,serialize]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Selector
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Selector.prepend_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Selector.emit_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Selector.prepend_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Selector.emit_spec
