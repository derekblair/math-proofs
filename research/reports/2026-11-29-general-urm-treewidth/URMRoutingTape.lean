import URMRoutingLayout

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing
def codeBits (n m : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => codeBits n m j + blockBits n m j

def tapeBits (n m r : ℕ) := codeBits n m r + pinBits n m r

theorem codeBits_eq (n m r : ℕ) :
    codeBits n m r = r*r + r + 2*r*(cellBits n m + m) := by
  induction r with
  | zero => simp [codeBits]
  | succ r ih =>
    rw [codeBits,ih,blockBits,pinBits]
    ring

theorem tapeBits_eq (n m r : ℕ) :
    tapeBits n m r = r*r + 2*r + (2*r+1)*(cellBits n m + m) := by
  rw [tapeBits,codeBits_eq,pinBits]
  ring

variable {V : Type} {n m r : ℕ}

/-- Assemble records once, in chronological order, even though a
register index counts backwards from the newest record. -/
def assemble (a : Address V m) : {j : ℕ} → Code V n m j → Bus (codeBits n m j)
  | _, .empty => zero 0
  | _, .push prev op => concatenate (assemble a prev)
      ((blockLayout n m _).write (block a op))

def tape (a : Address V m) (c : Machine V n m) : Bus (tapeBits n m c.length) :=
  concatenate (assemble a c.code) ((pinLayout n m c.length).write (pinWord a c.pin))

/-- With dimensions fixed, the only dynamic arguments are bits.
Neither vertex labels nor indexed register operands occur here. -/
def steps (b : Bank n m) : (j : ℕ) → Bus (codeBits n m j) → Output (Store n m j)
  | 0, _ => ⟨Fin.elim0,0⟩
  | j+1, t =>
    let s := steps b j (front (codeBits n m j) (blockBits n m j) t)
    let w := (blockLayout n m j).parse (back (codeBits n m j) (blockBits n m j) t)
    let z := dispatch b s.value w
    ⟨Fin.cases z.value s.value,s.gates + z.gates⟩

theorem steps_value (a : Address V m) (b : Bank n m) (c : Code V n m r) :
    (steps b r (assemble a c)).value = (execute (expandPorts a b) c).value := by
  induction c with
  | empty => rfl
  | push prev op ih =>
    simp only [assemble,steps,front_concat,back_concat,Layout.recover,ih,dispatch_value,execute]

/-- A universal block evaluator. The number of steps fixes the
widths of the instruction buses, independent of their contents. -/
def evalBits (n m r : ℕ) (t : Bus (tapeBits n m r)) (x : Bus (spanBits (2+(n+1)) m)) :
    Output (Cell n m) :=
  let b := (bankLayout n m).parse x
  let s := steps b r (front (codeBits n m r) (pinBits n m r) t)
  let w := (pinLayout n m r).parse (back (codeBits n m r) (pinBits n m r) t)
  let z := connect b s.value w
  ⟨z.value,s.gates + z.gates⟩

theorem evalBits_value (a : Address V m) (b : Bank n m) (c : Machine V n m) :
    (evalBits n m c.length (tape a c) ((bankLayout n m).write b)).value =
      (c.eval (expandPorts a b)).result.value := by
  simp only [evalBits,tape,front_concat,back_concat,Layout.recover,steps_value,connect_value]
  exact (answer_spec _ _ _).1.symm

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.codeBits_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.tapeBits_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.steps_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.evalBits_value
