import URMRoutingBalance

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing
variable {m : ℕ}

/-- The decision list is fixed before the query. Inserting or
erasing at its current position only changes one wire source. -/
def patchBit (i : Fin m) (v : Bool) (x : Bus m) : Bus m :=
  fun j => if j = i then v else x j

def turn (i : Fin m) (take : Bool) (q d : Bus m) : Output (Bus m × Bus m) :=
  let l := selectBus m take (patchBit i true q) q
  let r := selectBus m take d (patchBit i false d)
  ⟨(l.value,r.value),l.gates + r.gates⟩

theorem turn_gates (i : Fin m) (take : Bool) (q d : Bus m) : (turn i take q d).gates = 6*m := by
  simp only [turn,selectBus]
  omega

theorem turn_yes (i : Fin m) (q d : Bus m) :
    (turn i true q d).value = (patchBit i true q,d) := by
  simp only [turn,selectBus_spec,if_true]

theorem turn_no (i : Fin m) (q d : Bus m) :
    (turn i false q d).value = (q,patchBit i false d) := by
  simp only [turn,selectBus_spec,Bool.false_eq_true,if_false]

/-- One exclusion probe at every position, including repeated
positions. The recursive call follows a single pair of mask buses. -/
def descend (p : Probe m) : List (Fin m) → Bus m → Bus m → Bus (m+1) → Output (Bus m)
  | [], q, _, _ => ⟨q,0⟩
  | i::tail, q, d, x =>
    let a := p q (patchBit i false d)
    let b := balance x a.value
    let s := turn i b.value.2 q d
    let z := descend p tail s.value.1 s.value.2 b.value.1
    ⟨z.value,a.gates + b.gates + s.gates + z.gates⟩

def ascend (p : Probe m) : List (Fin m) → Bus m → Bus m → Bus m → Output (Bus (m+1))
  | [], _, _, _ => ⟨zero (m+1),0⟩
  | i::tail, q, d, x =>
    let a := p q (patchBit i false d)
    let s := turn i (x i) q d
    let b := ascend p tail s.value.1 s.value.2 x
    let z := offset (x i) a.value b.value
    ⟨z.value,a.gates + s.gates + b.gates + z.gates⟩

variable {p : Probe m} {C : ℕ}

theorem descend_gates (cost : ∀ q d, (p q d).gates = C)
    (es : List (Fin m)) (q d : Bus m) (x : Bus (m+1)) :
    (descend p es q d x).gates = es.length * (C + 6*m + 9*(m+1)) := by
  induction es generalizing q d x with
  | nil => simp [descend]
  | cons i tail ih =>
    simp only [descend,cost,balance_gates,turn_gates,ih,List.length_cons]
    ring

theorem ascend_gates (cost : ∀ q d, (p q d).gates = C)
    (es : List (Fin m)) (q d x : Bus m) :
    (ascend p es q d x).gates = es.length * (C + 6*m + 6*(m+1)) := by
  induction es generalizing q d with
  | nil => simp [ascend]
  | cons i tail ih =>
    simp only [ascend,cost,turn_gates,offset_gates,ih,List.length_cons]
    ring

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.turn_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.turn_yes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.turn_no
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.descend_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.ascend_gates
