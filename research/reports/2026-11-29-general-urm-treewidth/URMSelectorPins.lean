import URMSelectorCodes

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Selector
open Assembly Routing KeyBits

/-- Fixed-size operands. The bit renderer has no access to edge
names, typed register indices or an equality test on either. -/
structure Operand (w h n m : ℕ) where
  base : Cell n m
  useEdge : Bool
  edge : Bus w
  useReg : Bool
  reg : Bus h

structure Instruction (w h n m : ℕ) where
  skip : Bool
  alt : Bool
  left : Operand w h n m
  right : Operand w h n m

variable {V : Type} {w h n m j : ℕ}

def expandPin (es : Fin m → Bus w) (j : ℕ) (a : Operand w h n m) :
    Output (PinWord n m j) :=
  let e := decodeBank es a.useEdge a.edge
  let r := decodeBank (indices h j) a.useReg a.reg
  ⟨⟨a.base,e.value,r.value⟩,e.gates+r.gates⟩

def expandOp (es : Fin m → Bus w) (j : ℕ) (a : Instruction w h n m) :
    Output (Block n m j) :=
  let x := expandPin es j a.left
  let y := expandPin es j a.right
  ⟨⟨a.skip,a.alt,x.value,y.value⟩,x.gates+y.gates⟩

def pinCost (w h m j : ℕ) := m*(2*w+2) + j*(2*h+2)

theorem expandPin_gates (es : Fin m → Bus w) (j : ℕ) (a : Operand w h n m) :
    (expandPin es j a).gates = pinCost w h m j := by
  simp only [expandPin,decodeBank_gates,pinCost]

theorem expandOp_gates (es : Fin m → Bus w) (j : ℕ) (a : Instruction w h n m) :
    (expandOp es j a).gates = 2*pinCost w h m j := by
  simp only [expandOp,expandPin_gates,two_mul]

/-- Reference encodings of the assembler's typed operands and records. -/
def operand (h : ℕ) (p : BitField (Sym2 V) w) : Pin V n m j → Operand w h n m
  | .literal x => ⟨x,false,zero w,false,zero h⟩
  | .edge e r => ⟨⟨false,⟨biased n 0,r⟩⟩,true,p.bits e,false,zero h⟩
  | .reg i => ⟨⟨false,⟨biased n 0,zero (width m)⟩⟩,false,zero w,true,digits h i.val⟩

def instruction (h : ℕ) (p : BitField (Sym2 V) w) : Op V n m j → Instruction w h n m
  | .skip e x =>
    let a : Operand w h n m := ⟨⟨false,x⟩,true,p.bits e,false,zero h⟩
    ⟨true,false,a,a⟩
  | .mul x y => ⟨false,false,operand h p x,operand h p y⟩
  | .alt x y => ⟨false,true,operand h p x,operand h p y⟩

variable [DecidableEq V]

theorem expandPin_value (p : BitField (Sym2 V) w) (es : Fin m → Sym2 V)
    (x : Pin V n m j) (fit : j ≤ 2^h) :
    (expandPin (fun i => p.bits (es i)) j (operand h p x)).value = renderPin es x := by
  cases x <;> simp only [operand,expandPin,decodeBank_off,decode_edges p es,decode_regs fit,renderPin]

theorem expandOp_value (p : BitField (Sym2 V) w) (es : Fin m → Sym2 V)
    (op : Op V n m j) (fit : j ≤ 2^h) :
    (expandOp (fun i => p.bits (es i)) j (instruction h p op)).value = renderBlock es op := by
  cases op with
  | skip e x =>
    simp only [instruction,expandOp,expandPin,decodeBank_off,decode_edges p es,renderBlock]
  | mul x y =>
    simp only [instruction,expandOp,expandPin_value p es x fit,expandPin_value p es y fit,renderBlock]
  | alt x y =>
    simp only [instruction,expandOp,expandPin_value p es x fit,expandPin_value p es y fit,renderBlock]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Selector
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Selector.expandPin_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Selector.expandOp_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Selector.expandPin_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Selector.expandOp_value
