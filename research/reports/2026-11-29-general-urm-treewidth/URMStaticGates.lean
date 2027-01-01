import URMRadixScoreFields

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static
open URMChoice

/-- A disabled row still occupies its place in the circuit. Its two
payloads may be arbitrary. A live zero residue is a different case. -/
structure Cell (n m : ℕ) where
  live : Bool
  data : Wires n m

variable {n m : ℕ}

def readCell (x : Cell n m) : Option (Value (Word m)) :=
  if x.live then some (readValue x.data) else none

def tensor {R : Type} [CommRing R] : Option (Value R) → Option (Value R) → Option (Value R)
  | none, _ => none
  | some x, y => scale x y

def product (x y : Cell n m) : Output (Cell n m) :=
  let z := productValue x.data y.data
  ⟨⟨x.live && y.live,z.value⟩,z.gates + 1⟩

def mux (a : Bool) (x y : Wires n m) : Output (Wires n m) :=
  let u := selectBus (n+1) a x.objective y.objective
  let v := selectBus (width m) a x.residue y.residue
  ⟨⟨u.value,v.value⟩,u.gates + v.gates⟩

theorem mux_spec (a : Bool) (x y : Wires n m) :
    (mux a x y).value = if a then x else y := by
  simp only [mux,selectBus_spec]
  cases a <;> rfl

/-- Always run the competition. If just one operand is live,
bypass the competition with its original wires. -/
def compete (x y : Cell n m) : Output (Cell n m) :=
  let z := bestValue x.data y.data
  let u := mux x.live z.value y.data
  let v := mux y.live u.value x.data
  ⟨⟨x.live || y.live,v.value⟩,z.gates + u.gates + v.gates + 1⟩

def priceP (n m : ℕ) := 10*(n+1) + 11*width m*width m + 1
def priceA (n m : ℕ) := 21*(n+1) + 13*width m + 1

theorem product_gates (x y : Cell n m) : (product x y).gates = priceP n m := by
  simp only [product,priceP,productValue_gates]

theorem compete_gates (x y : Cell n m) : (compete x y).gates = priceA n m := by
  simp only [compete,bestValue_gates,mux,selectBus,priceA]
  omega

theorem product_spec (x y : Cell n m)
    (fit : x.live = true → y.live = true →
      ((readValue x.data).1 + (readValue y.data).1).natAbs < 2^n) :
    readCell (product x y).value = tensor (readCell x) (readCell y) := by
  cases hx : x.live <;> cases hy : y.live <;>
    simp [readCell,product,hx,hy,tensor,scale]
  exact productValue_spec x.data y.data (fit hx hy)

theorem compete_spec (x y : Cell n m) :
    readCell (compete x y).value = plus (readCell x) (readCell y) := by
  cases hx : x.live <;> cases hy : y.live <;>
    simp [readCell,compete,mux_spec,hx,hy,bestValue_spec,plus]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.mux_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.product_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.compete_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.product_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.compete_spec
