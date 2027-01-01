import URMRoutingPin

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing
structure Block (n m j : ℕ) where
  skip : Bool
  alt : Bool
  left : PinWord n m j
  right : PinWord n m j

variable {V : Type} {n m j : ℕ}

def block (a : Address V m) : Op V n m j → Block n m j
  | .skip e x =>
    let p : PinWord n m j := ⟨⟨false,x⟩,mark (a e),zero j⟩
    ⟨true,false,p,p⟩
  | .mul x y => ⟨false,false,pinWord a x,pinWord a y⟩
  | .alt x y => ⟨false,true,pinWord a x,pinWord a y⟩

def bypass (b : Bank n m) (x : PinWord n m j) : Output (Cell n m) :=
  let z := route x.base m x.edges fun i => ⟨(b i).required,x.base.data⟩
  ⟨⟨Bool.xor z.value.live true,z.value.data⟩,z.gates + 1⟩

theorem bypass_gates (b : Bank n m) (x : PinWord n m j) :
    (bypass b x).gates = muxPrice n m * m + 1 := by
  simp only [bypass,route_gates]

/-- The opcode and all selectors are data. Both arithmetic blocks
and the skip path run unconditionally on every instruction. -/
def dispatch (b : Bank n m) (s : Store n m j) (w : Block n m j) : Output (Cell n m) :=
  let x := connect b s w.left
  let y := connect b s w.right
  let p := product x.value y.value
  let q := compete x.value y.value
  let u := blend w.alt q.value p.value
  let v := bypass b w.left
  let z := blend w.skip v.value u.value
  ⟨z.value,x.gates + y.gates + p.gates + q.gates + u.gates + v.gates + z.gates⟩

def blockPrice (n m j : ℕ) :=
  priceP n m + priceA n m + 1 + muxPrice n m * (3*m + 2*j + 2)

theorem dispatch_gates (b : Bank n m) (s : Store n m j) (w : Block n m j) :
    (dispatch b s w).gates = blockPrice n m j := by
  simp only [dispatch,connect_gates,product_gates,compete_gates,blend_gates,bypass_gates,
    blockPrice]
  ring

theorem dispatch_value (a : Address V m) (b : Bank n m) (s : Store n m j)
    (op : Op V n m j) :
    (dispatch b s (block a op)).value = (issue (expandPorts a b) s op).value := by
  cases op with
  | skip e x =>
    cases h : a e <;> simp only [dispatch,block,blend_value,if_true,bypass,expandPorts,
      issue,h,lookup,mark,route_empty,route_hot]
  | mul x y =>
    simp only [dispatch,block,blend_value,Bool.false_eq_true,if_false,connect_value,issue]
  | alt x y =>
    simp only [dispatch,block,blend_value,Bool.false_eq_true,if_false,if_true,connect_value,issue]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.bypass_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.dispatch_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.dispatch_value
