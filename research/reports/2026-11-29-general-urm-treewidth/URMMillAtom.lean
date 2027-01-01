import URMMillExecute

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
open Forest.Stream.Returns (Head putBit getBit)

inductive Node where
  | dispatch (s : State)
  | pop (s : State) (i : Port) (k : Option Bool → Code)
  | push (s : State) (i : Port) (b : Bool) (c : Code)
  | gate (s : State) (g : Op) (a b : Bool) (k : Bool → Code)

def enter (s : State) : Code → Node
  | .exit p => .dispatch {s with phase := p}
  | .pop i k => .pop s i k
  | .push i b c => .push s i b c
  | .gate g a b k => .gate s g a b k

/-- One dispatch, observed pop, push or binary gate. The
natural number reports the price and is never an operand. -/
def tick : Node → Option (ℕ × Node)
  | .dispatch s =>
    match s.phase with
    | .halt => none
    | _ => some (1,enter s (code s.phase))
  | .pop s i k =>
    match getBit (readHead s i) with
    | none => some (1,enter s (k none))
    | some (b,v) => some (3,enter (writeHead s v i) (k (some b)))
  | .push s i b c => some (2,enter (writeHead s (putBit b (readHead s i)) i) c)
  | .gate s g a b k => some (1,enter s (k (bitOp g a b)))

inductive Atoms : Node → ℕ → Node → Prop where
  | nil (x) : Atoms x 0 x
  | cons {x y z : Node} {p w : ℕ} (go : tick x = some (p,y))
      (tail : Atoms y w z) : Atoms x (p+w) z

theorem Atoms.join {x y z : Node} {p w : ℕ} (a : Atoms x p y) (b : Atoms y w z) :
    Atoms x (p+w) z := by
  induction a with
  | nil => simpa only [zero_add] using b
  | cons go _ ih =>
    rw [add_assoc]
    exact Atoms.cons go (ih b)

theorem execute_atoms (c : Code) (s : State) :
    Atoms (enter s c) (execute c s).2 (.dispatch (execute c s).1) := by
  induction c generalizing s with
  | exit p => exact Atoms.nil _
  | pop i k ih =>
    cases e : getBit (readHead s i) with
    | none =>
      have h : tick (.pop s i k) = some (1,enter s (k none)) := by rw [tick,e]
      simp only [execute,e,bill]
      exact Atoms.cons h (ih none s)
    | some pair =>
      obtain ⟨b,v⟩ := pair
      have h : tick (.pop s i k) = some (3,enter (writeHead s v i) (k (some b))) := by
        rw [tick,e]
      simp only [execute,e,bill]
      exact Atoms.cons h (ih (some b) (writeHead s v i))
  | push i b c ih =>
    exact Atoms.cons (x:=.push s i b c) (p:=2) rfl
      (ih (writeHead s (putBit b (readHead s i)) i))
  | gate g a b k ih =>
    exact Atoms.cons (x:=.gate s g a b k) (p:=1) rfl (ih (bitOp g a b) s)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.Atoms.join
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.execute_atoms
