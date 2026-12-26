import URMRoutingMux

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing
/-- The dynamic input for one introduced edge. -/
structure Socket (n : ℕ) where
  required : Bool
  allowed : Bool
  weight : Bus (n+1)

abbrev Bank (n m : ℕ) := Fin m → Socket n
abbrev Address (V : Type) (m : ℕ) := Sym2 V → Option (Fin m)

/-- The two selector buses are independent. A literal uses neither. -/
structure PinWord (n m j : ℕ) where
  base : Cell n m
  edges : Bus m
  regs : Bus j

variable {V : Type} {n m j : ℕ}

def lookup (b : Bank n m) : Option (Fin m) → Socket n
  | none => ⟨false,false,biased n 0⟩
  | some i => b i

def expandPorts (a : Address V m) (b : Bank n m) : Ports V n :=
  ⟨fun e => (lookup b (a e)).required,fun e => (lookup b (a e)).allowed,
    fun e => (lookup b (a e)).weight⟩

def mark : Option (Fin m) → Bus m
  | none => zero m
  | some i => hot i

def pinWord (a : Address V m) : Pin V n m j → PinWord n m j
  | .literal x => ⟨x,zero m,zero j⟩
  | .edge e r => ⟨⟨false,⟨biased n 0,r⟩⟩,mark (a e),zero j⟩
  | .reg i => ⟨⟨false,⟨biased n 0,zero (width m)⟩⟩,zero m,hot i⟩

/-- The edge input supplies the allowed bit and weight. Its local
residue comes from the instruction, even for two uses of one edge. -/
def connect (b : Bank n m) (s : Store n m j) (x : PinWord n m j) :
    Output (Cell n m) :=
  let e := route x.base m x.edges fun i =>
    ⟨(b i).allowed,⟨(b i).weight,x.base.data.residue⟩⟩
  let z := route e.value j x.regs s
  ⟨z.value,e.gates + z.gates⟩

theorem connect_gates (b : Bank n m) (s : Store n m j) (x : PinWord n m j) :
    (connect b s x).gates = muxPrice n m * (m+j) := by
  simp only [connect,route_gates,mul_add]

theorem connect_value (a : Address V m) (b : Bank n m) (s : Store n m j)
    (x : Pin V n m j) :
    (connect b s (pinWord a x)).value = sample (expandPorts a b) s x := by
  cases x with
  | literal x => simp only [connect,pinWord,route_empty,sample]
  | reg i => simp only [connect,pinWord,route_hot,sample]
  | edge e r =>
    cases h : a e <;>
      simp only [connect,pinWord,sample,expandPorts,h,lookup,mark,route_empty,route_hot]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.connect_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.connect_value
